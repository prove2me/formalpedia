-- Prove2me | solution 2 for GlobalTheory.Cusp.Model.k_columnFlag_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:43.422484+00:00
-- url     : https://prove2.me/submissions/68ab7f74-6651-4f44-94be-8a82ed294c25

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) : (columnFlag (isIsoSub_four D)).k = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
