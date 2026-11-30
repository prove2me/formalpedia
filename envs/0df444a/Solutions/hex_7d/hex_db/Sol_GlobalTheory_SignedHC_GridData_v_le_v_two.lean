-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.v_le_v_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:17:04.206492+00:00
-- url     : https://prove2.me/submissions/1f796eb3-3201-4e0f-9fa1-ab381fede4ee

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {i : ℕ} (hi : 2 ≤ i) (hik : i ≤ G.k) : G.v G.k ≤ G.v i ∧ G.v i ≤ G.v 2 := by
  constructor
  · rcases hik.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (G.v_anti i G.k hi h le_rfl).le
  · rcases hi.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (G.v_anti 2 i le_rfl h hik).le
end GlobalTheory.SignedHC.GridData
