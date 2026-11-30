-- Prove2me | solution 1 for Scott1982.Constructive.mem_funion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:08:56.179794+00:00
-- url     : https://prove2.me/submissions/ddbee243-80c1-41fb-a5ba-b9a5e423f2f0

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Theorems.hex_12.hex_86.Thm_Scott1982_Constructive_mem_foldr_insert

set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]
namespace Scott1982.Constructive
theorem _root_.solution {a : α} {u v : Finset α} :
    a ∈ u ∪' v ↔ a ∈ u ∨ a ∈ v := mem_foldr_insert a u v.1
end Scott1982.Constructive
