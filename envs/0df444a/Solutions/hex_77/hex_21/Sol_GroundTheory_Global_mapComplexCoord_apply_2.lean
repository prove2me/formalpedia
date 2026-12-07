-- Prove2me | solution 2 for GroundTheory.Global.mapComplexCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:28:02.011229+00:00
-- url     : https://prove2.me/submissions/2e969355-6ea9-485d-a02a-94feb9a0106c

import Mathlib
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_ea.hex_74.Def_GroundTheory_GlobalFields_TateThesis_TraceFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical ComplexConjugate RealInnerProductSpace FourierTransform Real ENNReal SchwartzMap
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
omit [NumberField K]
theorem solution (a : ℂ ≃L[ℝ] ℂ) (x : mixedSpace K) :
    mapComplexCoord K a x = (x.1, fun w => a (x.2 w)) := by 
  rfl
