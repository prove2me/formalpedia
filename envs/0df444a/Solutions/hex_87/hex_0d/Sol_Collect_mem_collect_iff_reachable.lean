-- Prove2me | solution 1 for Collect.mem_collect_iff_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:10:59.176215+00:00
-- url     : https://prove2.me/submissions/dd420bef-2249-4ee7-8a29-cf509b3ecf86

import Definitions.hex_1c.hex_88.Def_Bdd_Basic
import Definitions.hex_12.hex_83.Def_Bdd_Collect
import Theorems.hex_2a.hex_af.Thm_Collect_collect_spec
import Theorems.hex_f2.hex_ef.Thm_Collect_collect_spec_reverse

set_option autoImplicit true
attribute [local instance_reducible] OBdd Bdd.Ordered
open Collect
namespace Collect
theorem _root_.solution {O : OBdd n m} {j : Fin m} :
    j ∈ collect O ↔ Pointer.Reachable O.1.heap O.1.root (.node j) := ⟨collect_spec_reverse, collect_spec⟩
end Collect
