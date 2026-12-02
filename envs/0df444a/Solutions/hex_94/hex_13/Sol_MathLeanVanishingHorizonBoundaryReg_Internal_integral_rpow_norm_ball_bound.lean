-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:55.464915+00:00
-- url     : https://prove2.me/submissions/97de209f-7877-4565-ba0f-6fcf00735e0d

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
import Theorems.hex_4c.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_rpow_dist_ball_eq_integral_rpow_norm_ball
import Theorems.hex_ba.hex_5d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_integral_rpow_norm_ball_eq

set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (params : OperatorParameters d)
    (β : ℝ) (hβ : -(d : ℝ) < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Ambient d, ∀ r : ℝ, 0 < r →
      ∫ y in ball x r, Real.rpow (dist x y) β ≤
        C * Real.rpow r ((d : ℝ) + β) := by
  let A : ℝ := (d : ℝ) * volume.real (ball (0 : Ambient d) 1) / ((d : ℝ) + β)
  have hdenom : 0 < (d : ℝ) + β := by linarith
  have hA : 0 ≤ A := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg) hdenom.le
  refine ⟨A + 1, by linarith, ?_⟩
  intro x r hr
  rw [integral_rpow_dist_ball_eq_integral_rpow_norm_ball,
    integral_rpow_norm_ball_eq params r β hβ hr]
  have hpow : 0 ≤ Real.rpow r ((d : ℝ) + β) := (Real.rpow_pos_of_pos hr _).le
  calc
    (d : ℝ) * volume.real (ball (0 : Ambient d) 1) *
          (Real.rpow r ((d : ℝ) + β) / ((d : ℝ) + β)) =
        A * Real.rpow r ((d : ℝ) + β) := by simp only [A]; ring
    _ ≤ (A + 1) * Real.rpow r ((d : ℝ) + β) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow
end MathLeanVanishingHorizonBoundaryReg.Internal
