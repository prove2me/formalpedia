-- Prove2me | solution 1 for GlobalTheory.T.character_of_spectral_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:42:04.759899+00:00
-- url     : https://prove2.me/submissions/a03609a6-5900-467a-aa9f-fca38973c758

import Mathlib
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_25.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterOfSpectralResultStatement
import Theorems.hex_cd.hex_da.Thm_GlobalTheory_HalfGeo_charSt_of_specSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SpecSt → CharSt := by
  first | exact @GlobalTheory.HalfGeo.charSt_of_specSt | exact GlobalTheory.HalfGeo.charSt_of_specSt | (intros; apply GlobalTheory.HalfGeo.charSt_of_specSt <;> assumption)
end _root_.GlobalTheory.T
