-- Prove2me | solution 1 for Kisage.protocol_intent_requires_settled_prestate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:08:58.7848+00:00
-- url     : https://prove2.me/submissions/d2c50c4e-dfb6-427c-a476-8cc3e126cd05

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {ex : EnvExecution}
    (h : Step s (.intent ex) s') :
    ∀ e, s.storeEntry = some e → e.pending = none := by
  cases h
  have hOwner : s.storeEntry = ex.beforeOwner := by assumption
  rw [hOwner]
  cases ex <;> simp [EnvExecution.beforeOwner]
end Kisage
