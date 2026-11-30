-- Prove2me | solution 1 for UpperTheory.Esk.CommutingOperatorTraces.R_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:39.702726+00:00
-- url     : https://prove2.me/submissions/ff84bd29-914f-4e80-9961-4600960145dc

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a4.hex_5f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RSubPowApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CommutingOperatorTraces
open Module Module.End
variable {J V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace UpperTheory.Esk.CommutingOperatorTraces
theorem _root_.solution (T : J → Module.End ℂ V) (hT : ∀ i j, T i * T j = T j * T i) (s : J → ℂ)
    (j : J) (x : E T s) : ((R T hT s j x : E T s) : V) = T j x := rfl
end UpperTheory.Esk.CommutingOperatorTraces
