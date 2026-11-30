-- Prove2me | solution 1 for GraphBlocks.IsNonseparable.sconn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:30:31.428135+00:00
-- url     : https://prove2.me/submissions/0869d5e9-b6a5-410e-860f-85aa26d3776a

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsNonseparable
theorem _root_.solution {S : Set V} (hS : IsNonseparable G S) : SConn G S :=
  (isNonseparable_iff.1 hS).1
end IsNonseparable
end GraphBlocks
