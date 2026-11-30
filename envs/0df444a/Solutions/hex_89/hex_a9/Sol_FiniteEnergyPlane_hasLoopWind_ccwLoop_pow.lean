-- Prove2me | solution 1 for FiniteEnergyPlane.hasLoopWind_ccwLoop_pow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T15:07:41.942428+00:00
-- url     : https://prove2.me/submissions/177e8abd-d39b-4107-be7b-290c73922762

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! The loop `t ↦ e^{2πikt}` has winding number `k`. -/
namespace FiniteEnergyPlane

open scoped ContDiff Real

theorem mw_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem mw_contDiff_ccwLoop : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))

theorem mw_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem hasLoopWind_ccwLoop_pow_aux (k : ℕ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  refine ⟨(mw_contDiff_ccwLoop.pow k).continuous, fun t => by
    simp only [mw_ccwLoop_periodic t], fun t => pow_ne_zero _ (by
      rw [← norm_ne_zero_iff, mw_norm_ccwLoop]; exact one_ne_zero),
    fun t => 2 * π * k * t, by fun_prop, fun t => ?_, by push_cast; ring⟩
  rw [norm_pow, mw_norm_ccwLoop, one_pow, Complex.ofReal_one, one_mul]
  simp only [ccwLoop, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring


end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (k : ℕ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k :=
  hasLoopWind_ccwLoop_pow_aux k
