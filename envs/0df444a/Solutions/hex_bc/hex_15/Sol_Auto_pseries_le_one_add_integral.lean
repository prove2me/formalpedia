-- Prove2me | solution 1 for Auto.pseries_le_one_add_integral
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:59:50.214187+00:00
-- url     : https://prove2.me/submissions/a6d49465-81e9-483c-b411-0c2f2c225d03

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{p : ℝ} (hp : 1 < p) (J : ℕ) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
      1 + ∫ x in (1 : ℝ)..(J : ℝ), x ^ (-p) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc ((1 : ℕ) : ℝ) (J : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by have := hx.1; push_cast at this; linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico hJ hanti
  have hsplit : ∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p) =
      1 + ∑ i ∈ Finset.Ico 1 J, ((i + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  rw [hsplit]
  push_cast at hint ⊢
  linarith
