-- Prove2me | solution 1 for Noba2021.Bridges.poissonMultipleArrivalMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:36:07.909452+00:00
-- url     : https://prove2.me/submissions/0259fe8d-562a-4e1c-b38e-e1b3d72f4585

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem solution (r : ℝ≥0) :
    (∫ i : ℕ, if 2 ≤ i then (i:ℝ) else 0 ∂poissonMeasure r) =
      (r:ℝ)*(1-Real.exp (-(r:ℝ))) ∧
    (∫ i : ℕ, if 2 ≤ i then (i:ℝ) else 0 ∂poissonMeasure r) ≤ (r:ℝ)^2 := by
  let R : ℝ := r
  let f (i : ℕ) := R^i/(i.factorial:ℝ)
  let g (i : ℕ) := Real.exp (-R)*R^i/(i.factorial:ℝ) * (if 2 ≤ i then (i:ℝ) else 0)
  have he : HasSum f (Real.exp R) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp R
  have hTail : HasSum (fun i => f (i+1)) (Real.exp R-1) := by
    simpa [f] using (hasSum_nat_add_iff' 1).mpr he
  have hf (i : ℕ) : g (i+2) = Real.exp (-R)*R*f (i+1) := by
    unfold g f
    rw [if_pos (by omega),Nat.factorial_succ,pow_succ]
    push_cast
    have H : ((i:ℝ)+1+1) ≠ 0 := by positivity
    have hF : ((i+1).factorial:ℝ) ≠ 0 := by positivity
    field_simp [H,hF] <;> ring
  have hg : HasSum g ((Real.exp (-R)*R)*(Real.exp R-1)) := by
    apply (hasSum_nat_add_iff' 2).1
    rw [show (∑ i ∈ Finset.range 2, g i)=0 by norm_num [Finset.sum_range_succ,g],sub_zero]
    simpa only [hf] using hTail.mul_left (Real.exp (-R)*R)
  have hs : (∫ i : ℕ, if 2 ≤ i then (i:ℝ) else 0 ∂poissonMeasure r) =
      R*(1-Real.exp (-R)) := by
    rw [integral_poissonMeasure]
    change (∑' i, g i) = _
    rw [hg.tsum_eq]
    have h : Real.exp (-R)*Real.exp R=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    linear_combination R*h
  refine ⟨hs,?_⟩
  rw [hs]
  have h := Real.add_one_le_exp (-R)
  have h' : 1-Real.exp (-R) ≤ R := by linarith
  simpa only [R,pow_two] using mul_le_mul_of_nonneg_left h' (show 0 ≤ R from r.coe_nonneg)
