-- Prove2me | solution 1 for GlobalTheory.ConcaveTwist.twV_gt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:28.517796+00:00
-- url     : https://prove2.me/submissions/5227a834-b238-4738-9331-de9b494ddb14

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 800000

private noncomputable abbrev vfun (T y : ℝ) : ℝ :=
  y + Real.log (1 + Real.exp (-T)) - Real.log (1 + Real.exp (y - T))
private noncomputable abbrev etafun (T y : ℝ) : ℝ :=
  2 + vfun T y + Real.log (1 + vfun T y)
private noncomputable abbrev pfun (T y : ℝ) : ℝ := (1 + Real.exp (y-T))⁻¹
private noncomputable abbrev eta1fun (T y : ℝ) : ℝ :=
  pfun T y * (1 + (1 + vfun T y)⁻¹)
private noncomputable abbrev eta2fun (T y : ℝ) : ℝ :=
  -(pfun T y * (1 - pfun T y)) * (1 + (1 + vfun T y)⁻¹) -
    pfun T y * (pfun T y * ((1 + vfun T y)^2)⁻¹)

private theorem v_ge_self (T y : ℝ) (hy : y ≤ 0) : y ≤ vfun T y := by
  have he : Real.exp (y - T) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (y - T))
    (add_le_add (le_refl 1) he)
  dsimp [vfun]
  linarith

private theorem v_le_self (T y : ℝ) (hy : 0 ≤ y) : vfun T y ≤ y := by
  have he : Real.exp (-T) ≤ Real.exp (y - T) := Real.exp_le_exp.mpr (by linarith)
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (-T))
    (add_le_add (le_refl 1) he)
  dsimp [vfun]
  linarith

private theorem v_nonneg (T y : ℝ) (hy : 0 ≤ y) : 0 ≤ vfun T y := by
  have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have hm : Real.exp (y-T) = Real.exp y * Real.exp (-T) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hab : 1 + Real.exp (y-T) ≤ Real.exp y * (1 + Real.exp (-T)) := by
    rw [hm]
    nlinarith
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (y-T)) hab
  rw [Real.log_mul (Real.exp_pos y).ne' (by positivity), Real.log_exp] at hl
  dsimp [vfun]
  linarith

private theorem v_gt (T y : ℝ) (hy : -(1:ℝ)/4 < y) : -(1:ℝ)/4 < vfun T y := by
  by_cases h : y ≤ 0
  · exact hy.trans_le (v_ge_self T y h)
  · exact lt_of_lt_of_le (by norm_num) (v_nonneg T y (le_of_not_ge h))

private theorem eta_pos (T y : ℝ) (hy : -(1:ℝ)/4 < y) : 0 < etafun T y := by
  have hv := v_gt T y hy
  have hx : 0 < 1 + vfun T y := by linarith
  have hi : (1 + vfun T y)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
      (show (1:ℝ)/2 ≤ 1 + vfun T y by linarith)
    norm_num [one_div] at h ⊢
    exact h
  have hl := Real.one_sub_inv_le_log_of_pos hx
  change 0 < 2 + vfun T y + Real.log (1 + vfun T y)
  linarith


theorem solution (T y : ℝ) (hy : -(1:ℝ)/4 < y) : -(1:ℝ)/4 < vfun T y := by
  exact v_gt T y hy

#print axioms solution
