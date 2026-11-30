-- Prove2me | solution 1 for GlobalTheory.T.tsen_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:24.10382+00:00
-- url     : https://prove2.me/submissions/d299f462-73a7-4c53-bb5d-7ef697b5f21a

import Mathlib
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenTheorem
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenTheoremStatement
import Theorems.hex_28.hex_c9.Thm_GlobalTheory_NeedB_tsen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.NeedB.Tsen := by
  first | exact @GlobalTheory.NeedB.tsen | exact GlobalTheory.NeedB.tsen | (intros; apply GlobalTheory.NeedB.tsen <;> assumption)
end _root_.GlobalTheory.T
