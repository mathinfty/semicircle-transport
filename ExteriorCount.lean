import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace Transport
variable {ι : Type*} [DecidableEq ι]

/-!
# A sign test for an exterior root count

This file treats the discrete part of Section 7. The input is a real
partition recursion with a local absolute-value bound. The final result
uses a monotone one-step crossing bound and a sign rule for the sampled
polynomial. None of the analytic estimates are assumed to follow from
this finite combinatorial argument.
-/

def incident (s : Finset ι) (i : ι) : Finset (Finset ι) :=
  s.powerset.filter fun t => i ∈ t ∧ 2 ≤ t.card

def Coherent (Z b : Finset ι → ℝ) (s : Finset ι) : Prop :=
  Z ∅ = 1 ∧
  ∀ t ⊆ s, ∀ i ∈ t, Z t = Z (t.erase i) + ∑ a ∈ incident t i, b a * Z (t \ a)

def Budget (b : Finset ι → ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, (∑ a ∈ incident s i, |b a| * 2 ^ (a.card - 1)) ≤ 1 / 2

private theorem incident_mono {s t : Finset ι} (i : ι) (h : t ⊆ s) :
    incident t i ⊆ incident s i := by
  intro a ha
  obtain ⟨has, hi⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp has).trans h), hi⟩

/-- The recursion is positive, and removing each site costs at most a
factor two. No a priori bound on the number of sites is needed. -/
theorem partition_positive {s : Finset ι} {Z b : Finset ι → ℝ}
    (recZ : Coherent Z b s) (budget : Budget b s) :
    ∀ t ⊆ s, 0 < Z t ∧ ∀ u ⊆ t, Z u ≤ 2 ^ (t.card - u.card) * Z t := by
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    have erase_bound (i : ι) (hi : i ∈ t) : Z (t.erase i) ≤ 2 * Z t := by
      have ⟨hp, hsmall⟩ := ih (t.erase i) (erase_ssubset hi) ((erase_subset _ _).trans ht)
      have loc : (∑ a ∈ incident t i, |b a| * 2 ^ (a.card - 1)) ≤ (1 / 2 : ℝ) := by
        apply le_trans _ (budget i (ht hi))
        exact sum_le_sum_of_subset_of_nonneg (incident_mono i ht) (by
          intro a _ _
          positivity)
      have total : |∑ a ∈ incident t i, b a * Z (t \ a)| ≤ 1 / 2 * Z (t.erase i) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right loc hp.le)
        rw [Finset.sum_mul]
        refine sum_le_sum ?_
        intro a ha
        obtain ⟨hat, hia, _⟩ := mem_filter.mp ha
        have ha' : a ⊆ t := mem_powerset.mp hat
        have he : t \ a ⊆ t.erase i := subset_erase.mpr
          ⟨sdiff_subset, fun h => (mem_sdiff.mp h).2 hia⟩
        have hlt : t \ a ⊂ t := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi)).2 hia⟩
        have pos' := (ih _ hlt (sdiff_subset.trans ht)).1
        have v := hsmall _ he
        have ce : (t.erase i).card - (t \ a).card = a.card - 1 := by
          rw [card_sdiff_of_subset ha', card_erase_of_mem hi]
          have := card_le_card ha'
          omega
        rw [ce] at v
        rw [abs_mul, abs_of_pos pos', mul_assoc]
        exact mul_le_mul_of_nonneg_left v (abs_nonneg _)
      linarith only [recZ.2 t ht i hi, (abs_le.mp total).1]
    constructor
    · rcases t.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, recZ.1]
        exact zero_lt_one
      have pos' := (ih (t.erase i) (erase_ssubset hi) ((erase_subset _ _).trans ht)).1
      linarith only [pos', erase_bound i hi]
    · intro u hu
      by_cases heq : u = t
      · simp [heq]
      have hs : u ⊂ t := ⟨hu, fun h => heq (Subset.antisymm hu h)⟩
      obtain ⟨i, hi, hiu⟩ := exists_of_ssubset hs
      have he : u ⊆ t.erase i := subset_erase.mpr ⟨hu, hiu⟩
      have v := (ih (t.erase i) (erase_ssubset hi) ((erase_subset _ _).trans ht)).2 u he
      refine v.trans ?_
      have ce : t.card - u.card = ((t.erase i).card - u.card) + 1 := by
        rw [card_erase_of_mem hi]
        have := card_lt_card hs
        omega
      rw [ce, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (erase_bound i hi) (by positivity)

/-- For a nonzero sampled value, its sign flips at each exterior root.
After division by the positive background value, the sampled value on
the set t is the product of the single-site factors times Z t. -/
def SignLaw (f : ι → ℝ) (Z : Finset ι → ℝ) (N : Finset ι → ℕ)
    (s : Finset ι) : Prop :=
  ∀ t ⊆ s, 0 < (-1 : ℝ) ^ N t * (∏ i ∈ t, f i) * Z t

/-- A single change can move the count by at most one. If the
single-site factor is negative, its displacement is positive. -/
def Crossing (f : ι → ℝ) (N : Finset ι → ℕ) (s : Finset ι) : Prop :=
  N ∅ = 0 ∧ ∀ t ⊆ s, ∀ i ∈ t,
    N (t.erase i) ≤ N t + 1 ∧ N t ≤ N (t.erase i) + 1 ∧
      (f i < 0 → N (t.erase i) ≤ N t)

def predicted (f : ι → ℝ) (t : Finset ι) : ℕ :=
  ∑ i ∈ t, if f i < 0 then 1 else 0

/-- The exact count on any subset passing the site test. -/
theorem exterior_count {s : Finset ι} {Z b : Finset ι → ℝ}
    {N : Finset ι → ℕ} {f : ι → ℝ}
    (recZ : Coherent Z b s) (budget : Budget b s)
    (sg : SignLaw f Z N s) (move : Crossing f N s) :
    ∀ t ⊆ s, N t = predicted f t := by
  have sign (t : Finset ι) (ht : t ⊆ s) :
      0 < (-1 : ℝ) ^ N t * (∏ i ∈ t, f i) := by
    exact pos_of_mul_pos_left (sg t ht) (partition_positive recZ budget t ht).1.le
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    rcases t.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he, move.1, predicted]
    have sub := (erase_subset i t).trans ht
    have prv := sign _ sub
    have now := sign _ ht
    rw [← prod_erase_mul t f hi] at now
    obtain ⟨m, h, dir⟩ := move.2 t ht i hi
    have step : predicted f t =
        predicted f (t.erase i) + (if f i < 0 then 1 else 0) :=
      (sum_erase_add t (fun j => if f j < 0 then (1 : ℕ) else 0) hi).symm
    rw [step, ← ih _ (erase_ssubset hi) sub]
    by_cases same : N t = N (t.erase i)
    · rw [same, ← mul_assoc] at now
      have hf : 0 < f i := pos_of_mul_pos_right now prv.le
      simp [not_lt_of_ge hf.le, same]
    · have flip : (-1 : ℝ) ^ N t = -((-1 : ℝ) ^ N (t.erase i)) := by
        rcases (show N t = N (t.erase i) + 1 ∨ N (t.erase i) = N t + 1 by omega) with h1 | h1
        · rw [h1, pow_succ, mul_neg_one]
        · rw [h1, pow_succ, mul_neg_one, neg_neg]
      rw [flip, ← mul_assoc, neg_mul, neg_mul, ← mul_neg] at now
      have hf : f i < 0 := neg_pos.mp (pos_of_mul_pos_right now prv.le)
      rw [ite_eq_left hf]
      have := dir hf
      omega

/-- Changes in the unresolved threshold band can only increase the
count, by at most one each. -/
theorem exterior_bracket {s t : Finset ι} {Z b : Finset ι → ℝ}
    {N : Finset ι → ℕ} {f : ι → ℝ}
    (recZ : Coherent Z b s) (budget : Budget b s)
    (sg : SignLaw f Z N s) (move : Crossing f N s)
    (hst : s ⊆ t)
    (rest : ∀ v ⊆ t, s ⊆ v → ∀ i ∈ v \ s,
      N (v.erase i) ≤ N v ∧ N v ≤ N (v.erase i) + 1) :
    predicted f s ≤ N t ∧ N t ≤ predicted f s + (t.card - s.card) := by
  suffices h : ∀ v ⊆ t, s ⊆ v →
      predicted f s ≤ N v ∧ N v ≤ predicted f s + (v.card - s.card) from
    h t (Subset.refl _) hst
  intro v
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    intro hv hsv
    by_cases he : s = v
    · subst v
      simp [exterior_count recZ budget sg move s (Subset.refl _)]
    have hs : s ⊂ v := ⟨hsv, fun h => he (Subset.antisymm hsv h)⟩
    obtain ⟨i, hi, hi'⟩ := exists_of_ssubset hs
    have he' : s ⊆ v.erase i := subset_erase.mpr ⟨hsv,hi'⟩
    have e := ih _ (erase_ssubset hi) ((erase_subset _ _).trans hv) he'
    have d := rest _ hv hsv i (mem_sdiff.mpr ⟨hi, hi'⟩)
    have := card_lt_card hs
    rw [card_erase_of_mem hi] at e
    omega

variable {κ : Type*} [DecidableEq κ]

def countAbove (r : Finset κ) (x : ℝ) (y : κ → ℝ) : ℕ :=
  ∑ j ∈ r, if x < y j then 1 else 0

private theorem sign_product (r : Finset κ) (x : ℝ) (y : κ → ℝ)
    (hne : (∏ j ∈ r, (x - y j)) ≠ 0) :
    0 < (-1 : ℝ) ^ countAbove r x y * (∏ j ∈ r, (x - y j)) := by
  unfold countAbove
  induction r using Finset.induction_on with
  | empty => simp
  | @insert j r hj ih =>
    rw [prod_insert hj] at hne
    rw [sum_insert hj, prod_insert hj, pow_add, mul_mul_mul_comm]
    have hn : (∏ k ∈ r, (x - y k)) ≠ 0 := right_ne_zero_of_mul hne
    have hd : x ≠ y j := sub_ne_zero.mp (left_ne_zero_of_mul hne)
    apply mul_pos _ (ih hn)
    split
    · next hx =>
      simp only [pow_one, neg_one_mul]
      exact neg_pos.mpr (sub_neg.mpr hx)
    · next hx =>
      simp only [pow_zero, one_mul]
      exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hd))

/-- Applied to actual root lists, the discrete count bracket needs just
the real product identity, nonzero single-coordinate factors, the
partition recursion, site bound and the local crossing conditions.
The labels of equal roots are counted separately. -/
theorem bracket_from_roots {s t : Finset ι} {Z b : Finset ι → ℝ}
    {f : ι → ℝ} {q₀ x : ℝ} {r : Finset κ} {y : Finset ι → κ → ℝ}
    (recZ : Coherent Z b s) (budget : Budget b s)
    (base : 0 < q₀) (good : ∀ i ∈ s, f i ≠ 0)
    (factor : ∀ u ⊆ s, (∏ j ∈ r, (x - y u j)) = q₀ * (∏ i ∈ u, f i) * Z u)
    (move : Crossing f (fun u => countAbove r x (y u)) s)
    (hst : s ⊆ t)
    (rest : ∀ v ⊆ t, s ⊆ v → ∀ i ∈ v \ s,
      countAbove r x (y (v.erase i)) ≤ countAbove r x (y v) ∧
      countAbove r x (y v) ≤ countAbove r x (y (v.erase i)) + 1) :
    predicted f s ≤ countAbove r x (y t) ∧
    countAbove r x (y t) ≤ predicted f s + (t.card - s.card) := by
  refine exterior_bracket recZ budget ?_ move hst rest
  intro u hu
  have nz : (∏ j ∈ r, (x - y u j)) ≠ 0 := by
    rw [factor u hu]
    exact mul_ne_zero (mul_ne_zero base.ne' (prod_ne_zero_iff.mpr (fun i hi => good i (hu hi))))
      (partition_positive recZ budget u hu).1.ne'
  have h := sign_product r x (y u) nz
  rw [factor u hu, ← mul_assoc, ← mul_assoc, mul_comm _ q₀, mul_assoc, mul_assoc] at h
  simpa only [mul_assoc] using pos_of_mul_pos_right h base.le

end Transport

#print axioms Transport.partition_positive
#print axioms Transport.exterior_count
#print axioms Transport.bracket_from_roots

