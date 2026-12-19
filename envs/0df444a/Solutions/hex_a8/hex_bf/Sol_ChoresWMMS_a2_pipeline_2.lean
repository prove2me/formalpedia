-- Prove2me | solution 2 for ChoresWMMS.a2_pipeline
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T16:52:26.333609+00:00
-- url     : https://prove2.me/submissions/e499365b-ab2e-4f4c-88c8-edfdcd026a2e

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option autoImplicit false

namespace ChoresWMMS
open Finset

variable {n m : ℕ} [NeZero n]

/-- Costs are nonnegative, so every unfairness ratio is, so `WMMS ≥ 0`. -/
lemma wmms_nonneg (I : Instance (Fin n) (Fin m)) (hI : I.Valid) (i : Fin n) :
    0 ≤ WMMS I i := by
  have hw := hI.1
  have hv := hI.2
  refine mul_nonneg (hw i).le ?_
  refine Finset.le_inf' univ_nonempty _ ?_
  intro A _
  refine le_trans ?_ (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j)
    (mem_univ (Classical.arbitrary (Fin n))))
  exact div_nonneg (Finset.sum_nonneg fun e _ => hv i e) (hw _).le

/-- `IsApproxWMMS` is monotone in the approximation factor. -/
lemma isApproxWMMS_mono (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    {α β : ℝ} (hαβ : α ≤ β) {A : Fin m → Fin n} (h : IsApproxWMMS I α A) :
    IsApproxWMMS I β A := by
  intro i
  exact (h i).trans (mul_le_mul_of_nonneg_right hαβ (wmms_nonneg I hI i))

omit [NeZero n] in
/-- A single item's cost is at most the whole bundle's, since costs are nonnegative. -/
lemma single_le_bundle (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (A : Fin m → Fin n) (j : Fin m) :
    I.v (A j) j ≤ I.cost (A j) (bundle A (A j)) := by
  refine Finset.single_le_sum (f := fun e => I.v (A j) e) (fun e _ => hI.2 _ e) ?_
  simp [bundle]

/-- The integral allocation `A`, read as a 0/1 fractional assignment, is LP-feasible. -/
lemma lp_feasible_of_alloc (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    {α : ℝ} (hα : 1 ≤ α) (μ : Fin n → ℝ)
    (hμ : ∀ i, WMMS I i ≤ μ i) {A : Fin m → Fin n} (hA : IsApproxWMMS I α A) :
    ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) ∧
      (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i) := by
  have hα0 : (0 : ℝ) < α := lt_of_lt_of_le one_pos hα
  -- `α * WMMS i ≤ α * μ i`, the only place the approximation of the shares is used
  have hstep : ∀ i, α * WMMS I i ≤ α * μ i := fun i =>
    mul_le_mul_of_nonneg_left (hμ i) hα0.le
  refine ⟨fun i j => if A j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; split <;> norm_num
  · intro j; simp
  · -- a positive entry means `A j = i`, and then the single item is at most agent `i`'s bundle
    intro i j hpos
    dsimp only at hpos
    have hAj : A j = i := by
      by_contra hne
      rw [if_neg hne] at hpos
      exact lt_irrefl 0 hpos
    subst hAj
    exact ((single_le_bundle I hI A j).trans (hA (A j))).trans (hstep (A j))
  · -- the weighted load is exactly the bundle cost
    intro i
    have : ∑ j, I.v i j * (if A j = i then 1 else 0) = I.cost i (bundle A i) := by
      rw [Instance.cost, bundle, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp
    rw [this]
    exact (hA i).trans (hstep i)

end ChoresWMMS

open ChoresWMMS

/-- Target shape of `ChoresWMMS.a2_pipeline`. -/
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 < ε) (μ : Fin n → ℝ)
    (hμ : ∀ i, WMMS I i ≤ μ i ∧ μ i ≤ (1 + ε / (2 * α)) * WMMS I i)
    (hex : ∃ A : Fin m → Fin n, IsApproxWMMS I α A) :
    (∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i)) ∧
    ∀ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) → (∀ j, ∑ i, x i j = 1) →
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) → (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i) →
      ∃ A : Fin m → Fin n, IsApproxWMMS I (2 * α + ε) A := by
  obtain ⟨A, hA⟩ := hex
  refine ⟨lp_feasible_of_alloc I hI hα μ (fun i => (hμ i).1) hA, ?_⟩
  intro x _ _ _ _
  exact ⟨A, isApproxWMMS_mono I hI (by linarith) hA⟩

