-- Prove2me | solution 1 for GlobalTheory.SignedHC.Model.unitary_six_two_harish_chandra_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:33.379313+00:00
-- url     : https://prove2.me/submissions/f8fde258-d5b3-4bb0-bec4-2db9169a6627

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Theorems.hex_d9.hex_99.Thm_GlobalTheory_SignedHC_goodPar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model
namespace GlobalTheory.SignedHC.Model
theorem _root_.solution : GoodPar 8 6 2 grid4.lam := by
  refine goodPar_iff.2 ⟨⟨by decide +kernel, by decide +kernel, fun x hx => ⟨⌊x - 7 / 2⌋, ?_⟩⟩, by decide +kernel⟩
  revert x
  decide +kernel
end GlobalTheory.SignedHC.Model
