-- Prove2me | solution 1 for GlobalTheory.T.spectral_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:24.56974+00:00
-- url     : https://prove2.me/submissions/a9af712d-7d53-4d47-855c-ed6c12818244

import Mathlib
import Definitions.hex_81.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResultStatement
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_HalfGeo_SpecProof_specSt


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
theorem _root_.solution : SpecSt := by
  first | exact @GlobalTheory.HalfGeo.SpecProof.specSt | exact GlobalTheory.HalfGeo.SpecProof.specSt | (intros; apply GlobalTheory.HalfGeo.SpecProof.specSt <;> assumption)
end _root_.GlobalTheory.T
