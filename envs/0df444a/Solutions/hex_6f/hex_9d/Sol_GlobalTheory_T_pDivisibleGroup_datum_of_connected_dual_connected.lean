-- Prove2me | solution 1 for GlobalTheory.T.pDivisibleGroup_datum_of_connected_dual_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:48.88906+00:00
-- url     : https://prove2.me/submissions/1261d2ac-e515-4021-bc41-a0968c20605b

import Mathlib
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnected
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_76.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnectedStatement
import Theorems.hex_9f.hex_93.Thm_GlobalTheory_PDivLat_hasDatum_of_conn_dual_conn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), (∀ G : PDivGroup p O, GlobalTheory.PDivLat.IsConn G → GlobalTheory.PDivLat.IsConn G.dual → HasDatum hε G) → ∀ G : PDivGroup p O, HasDatum hε G := by
  first | exact @GlobalTheory.PDivLat.hasDatum_of_conn_dual_conn | exact GlobalTheory.PDivLat.hasDatum_of_conn_dual_conn | (intros; apply GlobalTheory.PDivLat.hasDatum_of_conn_dual_conn <;> assumption)
end _root_.GlobalTheory.T
