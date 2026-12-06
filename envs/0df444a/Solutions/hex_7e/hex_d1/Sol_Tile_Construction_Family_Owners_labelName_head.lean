-- Prove2me | solution 1 for Tile.Construction.Family.Owners.labelName_head
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:21:34.879044+00:00
-- url     : https://prove2.me/submissions/2f889a7b-998b-4a6d-95ca-94b22b33d894

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Owners
section

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- Every RET source label begins `c43-r1-R` (the `RET:` driver) or `c43-r1-P` (the one PRB
literal). -/
theorem labelName_head_proof : ∀ k : Label,
    (Tile.Construction.Return.RoleData.labelName k).toList.take 8 = ("c43-r1-R" : String).toList ∨
      (Tile.Construction.Return.RoleData.labelName k).toList.take 8 =
          ("c43-r1-P" : String).toList := by
  decide +kernel

end Tile.Construction.Family.Owners



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.Owners in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry) in
open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Family.CensusA (RetFree) in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily) in
open Tile.Construction.Native.QT (rhoPow) in
theorem solution :
    ∀ k : Label,
    (Tile.Construction.Return.RoleData.labelName k).toList.take 8 = ("c43-r1-R" : String).toList ∨
      (Tile.Construction.Return.RoleData.labelName k).toList.take 8 =
          ("c43-r1-P" : String).toList :=
  @Tile.Construction.Family.Owners.labelName_head_proof
end
