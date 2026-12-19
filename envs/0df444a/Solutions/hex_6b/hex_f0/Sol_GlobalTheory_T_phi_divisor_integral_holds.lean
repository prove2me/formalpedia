-- Prove2me | solution 1 for GlobalTheory.T.phi_divisor_integral_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T18:02:09.784919+00:00
-- url     : https://prove2.me/submissions/1441a327-c4f6-4fec-85c6-0babc9ba0acb

import Mathlib
import Definitions.hex_53.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHoldsStatement
import Theorems.hex_05.hex_c1.Thm_GlobalTheory_TorRef_phiDivZSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef GlobalTheory.ShFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PhiDivZSt := by
  first | exact @GlobalTheory.TorRef.phiDivZSt | exact GlobalTheory.TorRef.phiDivZSt | (intros; apply GlobalTheory.TorRef.phiDivZSt <;> assumption)
end _root_.GlobalTheory.T
