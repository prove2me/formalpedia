-- Prove2me | solution 1 for Kyprianou.Ch05.creepingZeroUndershootKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:13.708734+00:00
-- url     : https://prove2.me/submissions/9de7e322-f978-450c-826e-9ca56ba086e8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Zero undershoot requires the pre-jump potential position v=x, a null singleton. The inner integral vanishes for every other v. -/
theorem solution
    (U Pi : Measure ℝ) (x : ℝ) (hU : U {x} = 0) :
    jumpPotentialKernel U Pi x (Ioi 0) {0} = 0 := by
  classical
  unfold jumpPotentialKernel
  calc
    _ = ∫⁻ _v : ℝ, (0 : ENNReal) ∂(U.restrict (Icc 0 x)) := by
      apply lintegral_congr_ae
      have hn : ∀ᵐ v ∂U, v ≠ x := ae_iff.mpr (by simpa using hU)
      filter_upwards [ae_mono Measure.restrict_le_self hn] with v hv
      calc
        _ = ∫⁻ _j : ℝ, (0 : ENNReal) ∂(Pi.restrict (Ioi (x-v))) := by
          apply lintegral_congr
          intro j
          have hne : x-v ≠ 0 := fun h => hv (by linarith)
          simp [hne]
        _ = 0 := lintegral_zero
    _ = 0 := lintegral_zero

