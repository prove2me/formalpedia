-- Prove2me | solution 1 for GlobalTheory.T.exists_etaleDieudonneBase_by_cartierDuality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:51:49.937726+00:00
-- url     : https://prove2.me/submissions/8a3e66d5-ebcb-41ca-b04d-057c89287234

import Mathlib
import Definitions.hex_80.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDuality
import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDualityStatement
import Theorems.hex_96.hex_29.Thm_GlobalTheory_dieuBase_isEt_of_isConn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Bc : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn)), ∃ Be : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsEt), Be.EtDual Bc := by
  first | exact @GlobalTheory.dieuBase_isEt_of_isConn | exact GlobalTheory.dieuBase_isEt_of_isConn | (intros; apply GlobalTheory.dieuBase_isEt_of_isConn <;> assumption)
end _root_.GlobalTheory.T
