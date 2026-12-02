-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.integral_rpow_dist_ball_eq_integral_rpow_norm_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:17.06804+00:00
-- url     : https://prove2.me/submissions/4122aa69-415a-48a3-a1e0-9e01049c8c3a

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals

set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ}
    (x : Ambient d) (r β : ℝ) :
    (∫ y in ball x r, Real.rpow (dist x y) β) =
      ∫ y in ball (0 : Ambient d) r, Real.rpow ‖y‖ β := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_add_right_eq_self
    ((ball x r).indicator (fun y : Ambient d ↦ Real.rpow (dist x y) β)) x]
  apply integral_congr_ae
  filter_upwards with y
  have hmem : y + x ∈ ball x r ↔ y ∈ ball (0 : Ambient d) r := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hy : y ∈ ball (0 : Ambient d) r
  · simp [hy, hmem.mpr hy, dist_eq_norm, norm_neg]
  · simp [hy, hmem.not.mpr hy]
end MathLeanVanishingHorizonBoundaryReg.Internal
