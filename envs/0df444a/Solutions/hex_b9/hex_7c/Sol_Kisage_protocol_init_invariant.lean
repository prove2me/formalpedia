-- Prove2me | solution 1 for Kisage.protocol_init_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:46:20.282906+00:00
-- url     : https://prove2.me/submissions/03f20cf7-8db0-46d9-9fe7-4eca6faf2947

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
import Theorems.hex_9d.hex_e8.Thm_Kisage_protocol_initial_invariant

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution : ProtocolInvariant initProtocolState := by
  apply protocol_initial_invariant <;> simp [EntryProvenance]
end Kisage
