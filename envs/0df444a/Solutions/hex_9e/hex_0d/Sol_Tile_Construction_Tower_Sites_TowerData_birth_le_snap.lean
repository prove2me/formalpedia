-- Prove2me | solution 1 for Tile.Construction.Tower.Sites.TowerData.birth_le_snap
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:26:30.844835+00:00
-- url     : https://prove2.me/submissions/e269e719-d8de-40db-bc84-3de6c15adcc7

import Definitions.hex_ce.hex_46.Def_Tile_Construction_Tower_HseExtraction_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Tower.Chronology
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem birth_le_snapStage {m : ℕ} {p : Position 3} (hp : p ∈ T.F m) :
    T.birth p ≤ T.snapStage m :=
  Finset.le_sup (f := T.birth) ((T.F_fin m).mem_toFinset.mpr hp)

theorem birth_le_snap_proof {p : Position 3} (hp : T.Present p) : T.birth p ≤ T.snap p :=
  T.birth_le_snapStage ⟨hp,le_refl _⟩

end TowerData

end

end Tile.Construction.Tower.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Sites in
open Tile.Construction.Tower.Sites.TowerData in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (T : TowerData code hcode hseed) {p : Position 3} (hp : T.Present p),
    T.birth p ≤ T.snap p :=
  @Tile.Construction.Tower.Sites.TowerData.birth_le_snap_proof
end
