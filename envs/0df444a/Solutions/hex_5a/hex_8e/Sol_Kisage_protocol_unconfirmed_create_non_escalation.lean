-- Prove2me | solution 1 for Kisage.protocol_unconfirmed_create_non_escalation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:58:40.252745+00:00
-- url     : https://prove2.me/submissions/7f27a945-9b48-4200-bd2b-eca4a853458e

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
import Theorems.hex_1d.hex_0e.Thm_Kisage_recovery_authorized_shape
import Theorems.hex_d2.hex_8e.Thm_Kisage_protocol_recovery_matches_pure
import Theorems.hex_4c.hex_44.Thm_Kisage_pureRecoverPath_unconfirmed_create_demoted


set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    {s s' : ProtocolState} {actor : ActorID} {granted : PermSet}
    (h : Step s (.recover actor granted) s') (e e' : OwnerEntry) (p : PendingIntent)
    (hOwner : s.storeEntry = some e) (hPend : e.pending = some p)
    (hPrev : p.previousEntry = none) (hAfter : s'.storeEntry = some e') :
    e'.origin = .modified := by
  obtain ⟨hAuth, hPure⟩ := protocol_recovery_matches_pure h
  have hv : (pureRecoverPath actor (some e) s.visibleEnv s.ancestor granted).virtualOwner = some e' := by
    simpa [hOwner] using hPure.symm.trans hAfter
  have ha : (pureRecoverPath actor (some e) s.visibleEnv s.ancestor granted).authorized = true := by
    simpa [hOwner] using hAuth
  have hp := (recovery_authorized_shape actor (some e) s.visibleEnv s.ancestor granted ha e' hv).2.1
  exact pureRecoverPath_unconfirmed_create_demoted actor e e' p _ _ _ hPend hPrev hv hp
end Kisage
