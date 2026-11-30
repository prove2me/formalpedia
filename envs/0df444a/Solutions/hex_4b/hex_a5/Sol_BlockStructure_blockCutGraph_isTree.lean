-- Prove2me | solution 1 for BlockStructure.blockCutGraph_isTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:17.54753+00:00
-- url     : https://prove2.me/submissions/78e689a1-f442-463e-968e-56467a890efb

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_9d.hex_27.Thm_GraphBlocks_blockCutGraph_isTree


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
namespace BlockStructure
theorem _root_.solution [Finite V] (hconn : G.Connected) : (blockCutGraph G).IsTree :=
  GraphBlocks.blockCutGraph_isTree G hconn
end BlockStructure
