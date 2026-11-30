-- Prove2me | solution 1 for Kisage.protocol_resolve_never_increases_delete_rights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:18.341309+00:00
-- url     : https://prove2.me/submissions/439cff6e-b21c-406b-b174-a1475b12487f

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s')
    (hResolve : (∃ a v p, lbl = .adopt a v p) ∨ (∃ a p, lbl = .release a p)) :
    ∀ e, s'.storeEntry = some e → e.origin = .modified ∧ e.pending = none := by
  cases h <;> simp_all
end Kisage
