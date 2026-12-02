-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_norm_ball_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:17.672417+00:00
-- url     : https://prove2.me/submissions/88880028-49b8-41be-afb4-71481c0650df

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals

set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (params : OperatorParameters d)
    (r β : ℝ) (hβ : -(d : ℝ) < β) (hr : 0 < r) :
    (∫ y in ball (0 : Ambient d) r, Real.rpow ‖y‖ β) =
      (d : ℝ) * volume.real (ball (0 : Ambient d) 1) *
        (Real.rpow r ((d : ℝ) + β) / ((d : ℝ) + β)) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
  let f : ℝ → ℝ := fun t ↦ (Iio r).indicator (fun t ↦ Real.rpow t β) t
  have hleft : (∫ y in ball (0 : Ambient d) r, Real.rpow ‖y‖ β) =
      ∫ y : Ambient d, f ‖y‖ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    simp only [f, Set.indicator_apply]
    have hmem : y ∈ ball (0 : Ambient d) r ↔ ‖y‖ ∈ Iio r := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hy : y ∈ ball (0 : Ambient d) r
    · simp [hy, hmem.mp hy]
    · simp [hy, hmem.not.mp hy]
  rw [hleft, integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have hradial : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y) =
      ∫ y in Ioo (0 : ℝ) r, Real.rpow y ((d : ℝ) - 1 + β) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with y
    simp only [f, Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
    by_cases hy0 : 0 < y <;> by_cases hyr : y < r
    · simp only [hy0, hyr, and_self, ↓reduceIte]
      rw [← Real.rpow_natCast]
      rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by
        have hd1 : 1 ≤ d := params.dimension_pos
        norm_cast]
      exact (Real.rpow_add hy0 ((d : ℝ) - 1) β).symm
    · simp [hy0, hyr]
    · simp [hy0, hyr]
    · simp [hy0, hyr]
  rw [hradial, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
  have hint := integral_rpow (a := 0) (b := r) (r := (d : ℝ) - 1 + β)
    (Or.inl (by linarith : -1 < (d : ℝ) - 1 + β))
  change (∫ x in (0 : ℝ)..r, Real.rpow x ((d : ℝ) - 1 + β)) = _ at hint
  rw [hint]
  rw [Real.zero_rpow (by linarith : (d : ℝ) - 1 + β + 1 ≠ 0)]
  rw [show (d : ℝ) - 1 + β + 1 = (d : ℝ) + β by ring]
  rw [Real.rpow_eq_pow]
  ring
end MathLeanVanishingHorizonBoundaryReg.Internal
