-- Prove2me | solution 1 for Kisage.protocol_foreign_pending_preserved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:08.887568+00:00
-- url     : https://prove2.me/submissions/bf9e062a-449a-4a1b-aac0-5b8e967e62b3

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s') : s'.unrelatedForeignPending = s.unrelatedForeignPending := by
  cases h <;> rfl
end Kisage
