-- Prove2me | solution 2 for Formalism.MainNotions.LeviCoordinates.rr_mem_GF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:03.07895+00:00
-- url     : https://prove2.me/submissions/d1384f19-ba80-410e-a1d0-70f22c1822b7

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
theorem solution (I : AutInst) (x : I.GA) : x ∈ rr_GF I ↔ x ∈ I.GFset := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
