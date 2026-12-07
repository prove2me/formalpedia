-- Prove2me | solution 1 for GlobalTheory.T.isFlagUnipotentMatrix_pi_iff_forall_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:59.774653+00:00
-- url     : https://prove2.me/submissions/a59af89f-0dbc-46fd-be4f-b816f6bea731

import Mathlib
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentMatrixPiIffForallEval
import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_db.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentMatrixPiIffForallEvalStatement
import Theorems.hex_15.hex_21.Thm_GlobalTheory_BesselChar_unip_pi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {n ρ : ℕ} (E : Matrix (Fin n) (Fin ρ) (ι → S)) (K : Matrix (Fin ρ) (Fin n) (ι → S)) (M : Matrix (Fin n) (Fin n) (ι → S)), GlobalTheory.BesselChar.Unip E K M ↔ ∀ i, GlobalTheory.BesselChar.Unip (E.map (Pi.evalRingHom (fun _ => S) i)) (K.map (Pi.evalRingHom (fun _ => S) i)) (M.map (Pi.evalRingHom (fun _ => S) i)) := by
  first | exact @GlobalTheory.BesselChar.unip_pi_iff | exact GlobalTheory.BesselChar.unip_pi_iff | (intros; apply GlobalTheory.BesselChar.unip_pi_iff <;> assumption)
end _root_.GlobalTheory.T
