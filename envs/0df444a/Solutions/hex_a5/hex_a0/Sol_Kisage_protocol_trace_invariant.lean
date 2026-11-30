-- Prove2me | solution 1 for Kisage.protocol_trace_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:46:29.819428+00:00
-- url     : https://prove2.me/submissions/f817a3af-1fb5-4115-979d-21e143827051

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
import Theorems.hex_9d.hex_e8.Thm_Kisage_protocol_initial_invariant
import Theorems.hex_73.hex_9e.Thm_Kisage_protocol_step_preserves_invariant

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s : ProtocolState} (hReach : Reachable s) : ProtocolInvariant s := by
  induction hReach with
  | initial obs owner reservation foreignPending history hHistory hExclusive =>
    exact protocol_initial_invariant obs owner reservation foreignPending history hHistory hExclusive
  | step _ hStep ih => exact protocol_step_preserves_invariant ih hStep
end Kisage
