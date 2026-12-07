-- Prove2me | solution 2 for GlobalTheory.BoundedPowerSeriesDisc.evalBounded_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:32.771891+00:00
-- url     : https://prove2.me/submissions/842b937e-9768-408d-a5f2-b8e023232c74

import Mathlib
import Definitions.hex_69.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SummableNormBoundedSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BoundedPowerSeriesDisc
open PowerSeries
variable {F : Type*} [NormedField F] [IsUltrametricDist F]
variable [CompleteSpace F]
variable (π : F) (hπ : ‖π‖ < 1)
theorem solution (f : boundedSeries F) :
    evalBounded π hπ f = ∑' n, coeff n (f : F⟦X⟧) * π ^ n := by 
  rfl
