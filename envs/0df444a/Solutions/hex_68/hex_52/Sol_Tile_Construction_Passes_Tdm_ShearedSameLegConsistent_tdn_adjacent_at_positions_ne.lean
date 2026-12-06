-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T23:02:23.317486+00:00
-- url     : https://prove2.me/submissions/dde5fc5e-d0a8-4cf8-8126-e4ba7df55497

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
import Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_03.hex_73.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_copy_pass_cells

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end Tile.Construction.Passes.Tdm.StationParents



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

theorem P3_P (c : Pt) : P3 (P c) = c := rfl

/-- Generated station cells are exactly the checked annotated shape cells. -/
theorem station_template (p : Parity) (b w : Bool) :
    liftSt (tabOdd p) b w = (ents p b w).map Ent.c := by
  have h := congrArg (List.map cellOf) (Tile.Construction.Passes.Lift.Lift1J.ents_map p b w)
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells] at h
  simpa only [List.map_map,Function.comp_def,cellOf,P3_P] using h.symm

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Passes.Tdm.TdnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent LL)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- The same full local station geometry is used in both families.
    Only position is projected; there is NO identification of tiles. -/
theorem relabelled_shape_positions (p b : Bool) (g : LL → String) :
    (((Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove g)).map Prod.fst) =
      (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map (fun en => P en.c) := by
  rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The exact column shift, arbitrary source spelling and unchanged
    renderer yield the common shape positions. -/
theorem shifted_shape_positions (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (g : LL → String) (turn : Fin 4) :
    (((Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)
      ((Tile.Construction.Passes.Tdn.StructJ.stationN p (w.bits[c.val]'c.isLt)).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove g))).map
      (fun m => (m.1,Tile.Construction.Passes.Out.OutgoingSource.plainTile turn m.2))).map
          Prod.fst) =
    (Tile.Construction.Passes.Tdn.StructJ.entsN p (w.bits[c.val]'c.isLt)).map
      (fun en => P (sx (32 * (c.val : Int)) en.c)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  have hp := congrArg (List.map
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length
          c.val)))
    (relabelled_shape_positions p (w.bits[c.val]'c.isLt) g)
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- TDN's original source, including bridges and full source spelling. -/
theorem tdnStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdnStation w j p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
    stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p (w.bits[c.val]'c.isLt)) turn

/-- TDM's different real source tile at *exactly* the same shape sites. -/
theorem tdmStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdmStation w j mu p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,
    Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq,stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p (w.bits[c.val]'c.isLt)) turn

end

end Tile.Construction.Passes.Tdm.TdnConsistent



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

theorem station_pair_checked (p : Parity) (b w v : Bool) :
    station_pair_check p b w v = true := by
  cases p <;> cases b <;> cases w <;> cases v <;> decide

/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

/-- At the same column the actual written/read bit coupling excludes the
only possible upper-store versus lower-reader overlap. -/
theorem station_pair_same_column_ne (p : Parity) (b w v : Bool) (a z : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) (hz : z ∈
        Tile.Construction.Travel.J.entsT p.flip w v)
    (haY : 16 ≤ a.c.2.1) (hzY : z.c.2.1 ≤ 3) :
    a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2) := by
  have ha' : a ∈ (Tile.Construction.Travel.J.entsT p b w).filter
      (fun a => decide (16 ≤ a.c.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have hz' : z ∈ (Tile.Construction.Travel.J.entsT p.flip w v).filter
      (fun z => decide (z.c.2.1 ≤ 3)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro hz hzY
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (station_pair_checked p b w v) a ha') z hz'
  simpa only [decide_eq_true_eq] using h

/-- Original adjacent station columns are disjoint once equal column
indices imply the actual read/write bit relation. Different-column
boundary exclusion requires no relation between their read bits. -/
theorem station_pair_positions_ne (p : Parity) (b w b' v : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b w)
    (hz : z ∈ Tile.Construction.Travel.J.entsT p.flip b' v) (c d : Nat)
    (hcouple : c = d → b' = w) :
    Tile.Construction.Chain.LiftOutBox.sx (32*(c:Int)) a.c ≠
      up17 (Tile.Construction.Chain.LiftOutBox.sx (32*(d:Int)) z.c) := by
  obtain ⟨hay0,hay1,hax,hanot,-⟩ := station_bounds p b w a ha
  obtain ⟨hzy0,hzy1,-,-,hzright⟩ := station_bounds p.flip b' v z hz
  obtain ⟨haxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p b w).slab a ha
  obtain ⟨hzxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p.flip b' v).slab z hz
  intro he
  have hx := congrArg (fun q : Pt => q.1) he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [Tile.Construction.Chain.LiftOutBox.sx,up17] at hx hy hh
  have haY : 16 ≤ a.c.2.1 := by omega
  have hzY : z.c.2.1 ≤ 3 := by omega
  have hax5 := hax haY
  by_cases hcd : c = d
  · have hread := hcouple hcd
    subst d
    subst b'
    apply station_pair_same_column_ne p b w v a z ha hz haY hzY
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hnear : c = d+1 := by omega
    have hzX : z.c.1 = 31 := by omega
    have haX : a.c.1 = -1 := by omega
    have hfork := hzright hzX hzY
    have hzY1 : z.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) hfork
    have hzZ0 : z.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) hfork
    apply hanot
    exact Prod.ext haX (Prod.ext (by change a.c.2.1 = 18; omega)
      (by change a.c.2.2 = 0; omega))

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

theorem rr_head_middle_check :
    ((headPiece.map Prod.fst).all fun a =>
      (segC .middle).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 1))) = true := by
  decide

theorem rr_head_head_check :
    ((headPiece.map Prod.fst).all fun a =>
      (headPiece.map Prod.fst).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 0))) = true := by
  decide

theorem rr_head_middle_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ segC .middle) :
    a + sh 0 ≠ up17 (b + sh 1) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_middle_check) a ha)) b hb)

theorem rr_head_head_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ headPiece.map Prod.fst) :
    a + sh 0 ≠ up17 (b + sh 0) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_head_check) a ha)) b hb)

theorem rr_high_before_tail (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 19 ≤ q.2.1) :
    q.1 < 32 * (L : ℤ) - 1 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hxa := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 a ha
    have hj : (j : ℤ) < L := by exact_mod_cast hjL
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at *
    omega
  · obtain ⟨a, ha, rfl⟩ := hh
    have hxa := head_box a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
    omega

theorem rr_top_is_head (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 25 ≤ q.2.1) :
    ∃ a ∈ headPiece.map Prod.fst, q = a + sh 0 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hya := (seg_y .middle a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact hh

/-- OLD emitted route / NEXT emitted route, with exactly the same width.
    The native +17 shift acts on the entire next return, including its
    head, and neither route contains its prospective LU. -/
theorem travel_RR (L : Nat) (hL : 2 ≤ L)
    (q r : Pt) (hq : q ∈ trvCells (L - 1))
    (hr : r ∈ trvCells (L - 1)) :
    q ≠ up17 r := by
  intro heq
  rcases route_cases L hL r hr with rh | rt | rf | rm | rhd
  · subst r
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rt
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby : 2 ≤ b.2.1 := by
        -- Original tail starts after (0,2,0), ending at the fork y=8.
        exact (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) b hb
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have hb0 : 0 ≤ b.1 := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rf
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .first b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    have hxa := (head_box a ha).2.1
    have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .first).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    have hcast : (2 : ℤ) ≤ L := by exact_mod_cast hL
    omega
  · obtain ⟨j, hj1, hjL, b, hb, rfl⟩ := rm
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .middle b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    by_cases hj : j = 1
    · subst j
      exact rr_head_middle_ne a b ha hb heq
    · have hj2 : (2 : ℤ) ≤ j := by omega
      have hxa := (head_box a ha).2.1
      have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 b hb |>.1
      have h := congrArg (fun x : Pt => x.1) heq
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
  · obtain ⟨b, hb, rfl⟩ := rhd
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (head_box b hb).2.2.1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    exact rr_head_head_ne a b ha hb heq

/-- OLD native station / NEXT emitted return. Only the next tail has
small enough y to meet the old station, and lies strictly beyond its
last possible high store column. -/
theorem travel_SR (L : Nat) (hL : 2 ≤ L) (p : Parity) (b v : Bool)
    (c : Nat) (hc : c < L) (a : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L-1)) :
    sx (32*(c:Int)) a.c ≠ up17 q := by
  obtain ⟨hay0,hay1,hax,-,-⟩ := station_bounds p b v a ha
  intro he
  have hx := congrArg (fun z : Pt => z.1) he
  have hy := congrArg (fun z : Pt => z.2.1) he
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [sx,up17,headCell,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := ht
    have hty : 2 ≤ t.2.1 := (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) t ht
    have htx := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 t ht
    simp [sx,up17,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := hf
    have hty := (seg_y .first t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨j,hj0,hjL,t,ht,rfl⟩ := hm
    have hty := (seg_y .middle t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨t,ht,rfl⟩ := hh
    have hty := (head_box t ht).2.2.1
    simp [sx,up17,sh] at hy
    omega

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

/-- Extract the installed source box directly from the same branch proof
as o_envelope. No box or liveness assumption is exposed to its caller. -/
theorem at_source_local_box {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧ LocalBox n (segAt bay idx) (ptOf a.1) := by
  refine ⟨at_frame_eq hA,?_⟩
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  have hL : 1 ≤ P.context.word.bits.length := by
    rw [hlen]
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
    omega
  have hstd : (∀ run, P.context.kind ≠ .delay run) →
      Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1) := by
    intro hk
    have hb := Tile.Construction.Passes.Out.OutgoingEnvelope.std_piece_box P hk hL f.turn ha
    rw [hlen] at hb
    exact hb
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rw [hcl.2.2.1] at hk
    cases hk
  | lift =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdm j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdn =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,-,-,-,-⟩ := hcl
    have hk : P.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [←hlen,hctx]
    have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hk
      (by rw [hrl]; have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n; omega) f.turn
          ha
    rw [hrl] at hb
    change Tile.Construction.Passes.Delay.Cube.dlyBoxR n (ptOf a.1)
    exact hb

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

/-- Only the four original station shapes are compared, at their actual
low coordinates. Widths, columns, words and pass indices remain symbolic. -/
theorem station_low_checked (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter (fun e => decide (e.c.2.1 ≤ 8))).all
      (fun e => decide (e.c ∈ (Tile.Construction.Travel.J.entsT
          (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The original negative station has an unchanged unsheared position
below the outer and north bridge bands. This identifies positions only. -/
theorem negative_station_low_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hy : e.c.2.1 ≤ 8) :
    e.c ∈ (Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map
        Ent.c := by
  have hm : e ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter
      (fun e => decide (e.c.2.1 ≤ 8)) :=
    List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩
  exact of_decide_eq_true (List.all_eq_true.mp (station_low_checked p b) e hm)

/-- Original fixed tail block, including its retained reset head. -/
theorem tail_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cT.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ (0,2,0) :: tailC)) = true := by decide

/-- Original first/middle lower path, west chain and fork. No list over
word lengths or controller states is evaluated. -/
theorem segment_low_checked (first : Bool) :
    ((Tile.Construction.Passes.Tdn.RouteJ.cS first).filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- The reference LU has y=18 and contributes nothing to this low band. -/
theorem head_low_checked :
    (Tile.Construction.Passes.Tdn.RouteJ.cH.filter (fun q => decide (q.2.1 ≤ 8))).all
      (fun q => decide (q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem low_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (q.2.1 ≤ 8))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : q.2.1 ≤ 8) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem offset_eq (q : Pt) (k : Nat) :
    q + Tile.Construction.Passes.Tdn.RouteJ.sh32 k = (q + (-31,0,0)) + sh (k+1) := by
  apply Prod.ext
  · simp only [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh,Prod.fst_add,Prod.fst,Nat.cast_add,
      Nat.cast_one]
    ring
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q + sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · left
      exact List.mem_map.mpr ⟨q,hq,by rw [he]⟩
    · exact Or.inr (ih (by omega))

/-- Symbolic repetition of the original fixed source blocks. The full
negative route's reference LU is harmless only because this is a low-band
projection: no LU is added to the target emitted TRAVEL body. -/
theorem negative_cells_low_unsheared (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Tdn.RouteJ.cellsR L) (hy : q.2.1 ≤ 8) :
    q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  unfold Tile.Construction.Passes.Tdn.RouteJ.cellsR at hq
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at hq
  change q ∈ headCell (L-1) :: Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells
      (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with ⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩ | ⟨a,ha,rfl⟩
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member tail_low_checked ha halow
    simp only [List.mem_cons] at hm
    have hoff : a + Tile.Construction.Passes.Tdn.RouteJ.sh32 ((L:Int)-1) =
        (a+(-31,0,0)) + sh L := by
      apply Prod.ext
      · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]; ring
      · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    rcases hm with he | hm
    · left
      simpa only [headCell,hlen,he] using hoff
    · exact Or.inr (Or.inl ⟨_,hm,hoff.symm⟩)
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member (segment_low_checked (decide (i+1=L))) ha halow
    have hoff := offset_eq a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have halow : a.2.1 ≤ 8 := by simpa [Tile.Construction.Passes.Tdn.RouteJ.sh32] using hy
    have hm := low_member head_low_checked ha halow
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    · apply Prod.ext <;> simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

/-- Actual arbitrary-spelling routeBody membership, with every full tile
retained until projecting its position. No new source-key premise is used. -/
theorem negative_route_low_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
      Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 Label)
    (a : Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 Label)
    (ha : a ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M L) (hy : a.1 1 ≤ 8) :
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (L-1) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) ha
  have hf := Tile.Construction.Passes.Tdn.RouteJ.routeM_fst M L
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at hf
  have hc : a.1 ∈ (Tile.Construction.Passes.Tdn.RouteJ.cellsR L).map P := by
    rw [←hf]
    exact List.mem_append_left _ hp
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hc
  have he : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=q := by rw [←heq]; rfl
  rw [he]
  apply negative_cells_low_unsheared L hL q hq
  change (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 ≤ 8 at hy
  rwa [he] at hy

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent



end

-- source: Tile.Construction.Passes.Delay.LegCrossConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LegCrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

theorem middle_member (q : Tile.Construction.Passes.Lift.Lift1J.Pt) (hq : q ∈ segC .middle)
    (k m : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    q+sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · exact Or.inl (List.mem_map.mpr ⟨q,hq,by rw [he]⟩)
    · exact Or.inr (ih (by omega))

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine NativeFrame RunContext RunKind)

open Tile.Construction.Passes.Lift.Lift1J (Ent Pt)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Travel.RouteOK (modeAt)

theorem tdm_station_high_checked (p b : Bool) :
    ((Tile.Construction.Passes.Tdn.StructJ.entsN p b).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (plus7 e.c ∈ (Tile.Construction.Travel.J.entsT
          (Tile.Construction.Passes.Tdn.StructJ.par p) b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The actual outer negative shear is inverted only above both crossing
bands. Original north17 bridges and actual read/write bits remain present. -/
theorem tdm_station_high_unsheared (p b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b) (hy : 16 ≤ e.c.2.1) :
    plus7 e.c ∈ (Tile.Construction.Travel.J.entsT (Tile.Construction.Passes.Tdn.StructJ.par p) b
        b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (tdm_station_high_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

theorem negative_tail_high_checked :
    Tile.Construction.Passes.Tdn.RouteJ.cT.all (fun q => decide (q.2.1 < 16)) = true := by decide

theorem negative_segment_high_checked (first : Bool) :
    ((Tile.Construction.Passes.Tdn.RouteJ.cS first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) =
          true := by
  cases first <;> decide

/-- Only eH is emitted: the reference LU at y18 is deliberately absent. -/
theorem negative_head_high_checked :
    ((Tile.Construction.Passes.Tdn.RouteJ.eH.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c).filter
      (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (plus7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem plus7_offset (q : Pt) (k : Nat) :
    plus7 (q+Tile.Construction.Passes.Tdn.RouteJ.sh32 k)=(plus7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]; ring
  · apply Prod.ext <;> simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

/-- Symbolic inverse shear on the original emitted routeBody. Arbitrary
source spelling and full tiles are retained until position projection;
no prospective LU is added on either side. -/
theorem tdm_route_high_unsheared (L : Nat) (hL : 2 ≤ L)
    {Label : Type} [DecidableEq Label]
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 Label)
    (a : PhysicalMove 3 Label) (ha : a ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M L)
    (hy : 16 ≤ a.1 1) : plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,Tile.Construction.Passes.Tdn.RouteJ.segG,
      List.mem_append,
    List.mem_map,List.mem_flatMap,List.mem_reverse,List.mem_range] at ha
  change plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈
    Tile.Construction.Passes.Out.BtermLiftJ.headCell (L-1) ::
        Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases ha with ⟨e,he,rfl⟩ | ⟨i,hi,⟨e,he,rfl⟩⟩ | ⟨e,he,rfl⟩
  · have hb := of_decide_eq_true (List.all_eq_true.mp negative_tail_high_checked e.c
      (List.mem_map.mpr ⟨e,he,rfl⟩))
    change e.c.2.1 < 16 at hb
    change 16 ≤ e.c.2.1+0 at hy
    omega
  · have hq : e.c ∈ Tile.Construction.Passes.Tdn.RouteJ.cS (decide (i+1=L)) :=
      List.mem_map.mpr ⟨e,List.mem_append.mpr he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member (negative_segment_high_checked (decide (i+1=L))) hq hhigh
    have hoff := plus7_offset e.c i
    have hpos : Tile.Construction.Passes.Lift.Lift1J.P3
        (Tile.Construction.Passes.Tdn.RouteJ.mvS M (Tile.Construction.Passes.Tdn.RouteJ.sh32 i)
        e).1 =
        e.c+Tile.Construction.Passes.Tdn.RouteJ.sh32 i := by rfl
    rw [hpos,hoff]
    by_cases heq : i+1=L
    · simp only [heq,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by rw [heq]⟩))
    · simp only [decide_eq_false_iff_not.mpr heq,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (middle_member _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hq : e.c ∈ Tile.Construction.Passes.Tdn.RouteJ.eH.map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c := List.mem_map.mpr ⟨e,he,rfl⟩
    have hhigh : 16 ≤ e.c.2.1 := by
      change 16 ≤ e.c.2.1+0 at hy
      omega
    have hm := high_member negative_head_high_checked hq hhigh
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    symm
    change plus7 (e.c+Tile.Construction.Passes.Tdn.RouteJ.sh32 0)=(plus7 e.c+(1,0,0))+sh 0
    apply Prod.ext
    · simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]
    · apply Prod.ext <;> simp [plus7,Tile.Construction.Passes.Tdn.RouteJ.sh32,sh]

end Tile.Construction.Passes.Delay.LegCrossConsistent



end

-- source: Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearedSameLegConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (trvCells up17)

open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun)

/-- Indexed source-template membership, before any position band is used. -/
theorem indexed_stations_member (p : Parity) :
    ∀ (shapes : List (Bool × Bool)) (i : Nat) (q : Pt),
      q ∈ Tile.Construction.Chain.LiftOutBox.stations (Tile.Construction.Chain.LiftOutBox.liftSt
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)) i shapes →
      ∃ (c : Fin shapes.length) (e : Ent),
        e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
        q=sx (32*((i+c.val:Nat):Int)) e.c := by
  intro shapes
  induction shapes with
  | nil => intro i q hq; simp [Tile.Construction.Chain.LiftOutBox.stations] at hq
  | cons shape shapes ih =>
    intro i q hq
    simp only [Tile.Construction.Chain.LiftOutBox.stations,List.mem_append,List.mem_map] at hq
    rcases hq with ⟨u,hu,rfl⟩ | hq
    · rw [Tile.Construction.Passes.Lift.CopyConsistent.station_template] at hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨0,by simp⟩,e,he,by simp only [Nat.add_zero]⟩
    · obtain ⟨c,e,he,heq⟩ := ih (i+1) q hq
      refine ⟨⟨c.val+1,by simp only [List.length_cons];omega⟩,e,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using he
      · have hi : i+1+c.val=i+(c.val+1) := by omega
        simpa only [hi] using heq

theorem liftPass_member (p : Parity) (shapes : List (Bool × Bool))
    (hn : 1 ≤ shapes.length) (q : Pt)
    (hq : q ∈ Tile.Construction.Chain.LiftOutBox.liftPass
        (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes) :
    (∃ (c : Fin shapes.length) (e : Ent),
      e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p shapes[c.val].1 shapes[c.val].2 ∧
          q=sx (32*(c.val:Int)) e.c) ∨
      q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR shapes.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  simp only [Tile.Construction.Chain.LiftOutBox.liftPass,List.mem_append] at hq
  rcases hq with hs | hr
  · obtain ⟨c,e,he,heq⟩ := indexed_stations_member p shapes 0 q hs
    exact Or.inl ⟨c,e,he,by simpa only [Nat.zero_add] using heq⟩
  · exact Or.inr (by rwa [Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) shapes.length hn])

theorem copy_position_cases (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) :
    (∃ (c : Fin w.bits.length) (e : Ent), e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p
        w.bits[c.val] w.bits[c.val] ∧
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=sx (32*(c.val:Int)) e.c) ∨
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
          (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR w.bits.length).map
          Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf := by
  have hw : w.bits ≠ [] := by intro he;rw [he] at hL;simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p j mu w.bits hw] at hp
  have hshape := liftPass_member p (w.bits.map (fun b => (b,b))) (by simp;omega) _ hp
  rcases hshape with ⟨c,e,he,heq⟩ | hr
  · have hc : c.val < w.bits.length := by simpa only [List.length_map] using c.isLt
    exact Or.inl ⟨⟨c.val,hc⟩,e,by simpa only [List.getElem_map] using he,heq⟩
  · exact Or.inr (by simpa only [List.length_map] using hr)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem sameleg_frame {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {delta : Int}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hdz : (legAt n bay idx).dz=delta) : g=f.shift (pos 0 17 delta) := by
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  exact (Tile.Construction.Passes.Out.OutgoingEnvelope.fr_succ n root bay s idx i hdz).symm

attribute [local irreducible] Tile.Construction.Travel.J.entsT
    Tile.Construction.Passes.Tdn.StructJ.entsN

theorem plus7_sx (d : Int) (q : Pt) : plus7 (sx d q)=sx d (plus7 q) := rfl

theorem negative_station_geometry (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Tdn.StructJ.entsN p w.bits[c.val]).map
      (fun e => P (sx (32*(c.val:Int)) e.c))) :
    (16 ≤ q 1 → NativeGeometry w.bits.length (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => w.bits[c.val]) (fun c => w.bits[c.val]) (plus7
          (Tile.Construction.Passes.Lift.Lift1J.P3 q))) ∧
    (q 1 ≤ 8 → NativeGeometry w.bits.length (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => w.bits[c.val]) (fun c => w.bits[c.val]) (Tile.Construction.Passes.Lift.Lift1J.P3
          q)) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  constructor
  · intro hy
    have hey : 16 ≤ e.c.2.1 := hy
    have hm := Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_station_high_unsheared p
        (w.bits[c.val]) e he hey
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp hm
    change z.c=plus7 e.c at hze
    exact Or.inl ⟨c,z,hz,by change plus7 (sx _ e.c)=_;rw [plus7_sx,←hze]⟩
  · intro hy
    have hey : e.c.2.1 ≤ 8 := hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp
      (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_station_low_unsheared p _ e he
          hey)
    exact Or.inl ⟨c,z,hz,by change sx _ e.c=_;rw [←hze]⟩

/-- Both original negative source families retain their actual row index,
spelling and full tiles until the position projection into a native band. -/
theorem negative_piece_geometry (piece : SourcePiece) (p : Bool)
    (hkind : NegativeKind p piece.context.kind) (turn : Fin 4)
    (hL : 2 ≤ piece.context.word.bits.length) (a : StringMove)
    (ha : a ∈ piece.moves turn) :
    (16 ≤ a.1 1 → NativeGeometry piece.context.word.bits.length
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => piece.context.word.bits[c.val]) (fun c => piece.context.word.bits[c.val])
      (plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1))) ∧
    (a.1 1 ≤ 8 → NativeGeometry piece.context.word.bits.length
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      (fun c => piece.context.word.bits[c.val]) (fun c => piece.context.word.bits[c.val])
      (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)) := by
  cases piece
  case tdmStation w j mu p' c =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    have hq := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdmStation_positions] at hq
    exact negative_station_geometry w p c a.1 hq
  case tdnStation w j p' c =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    have hq := List.mem_map_of_mem (f := Prod.fst) ha
    rw [Tile.Construction.Passes.Tdm.TdnConsistent.tdnStation_positions] at hq
    exact negative_station_geometry w p c a.1 hq
  case tdmRoute w j mu p' =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨m,hm,rfl⟩ := ha
    constructor
    · intro hy
      right
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_route_high_unsheared _ hL _ m hm
          hy
    · intro hy
      exact Or.inr
          (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_route_low_unsheared _ hL _
          m hm hy)
  case tdnRoute w j p' =>
    have hp : p'=p := by simpa [NegativeKind,SourcePiece.context] using hkind
    subst p'
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨m,hm,rfl⟩ := ha
    constructor
    · intro hy
      right
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_route_high_unsheared _ hL _ m hm
          hy
    · intro hy
      exact Or.inr
          (Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.negative_route_low_unsheared _ hL _
          m hm hy)
  all_goals simp [NegativeKind,SourcePiece.context] at hkind

theorem par_flip (p : Bool) : Tile.Construction.Passes.Tdn.StructJ.par
    (!p)=(Tile.Construction.Passes.Tdn.StructJ.par p).flip := by
  cases p <;> rfl

/-- The native four-case comparison for the actual negative source
families. Word metadata and the next source pass name remain independent. -/
theorem negative_bits_bands_ne (piece nextPiece : SourcePiece) (p : Bool)
    (hkind : NegativeKind p piece.context.kind)
    (hkind' : NegativeKind (!p) nextPiece.context.kind)
    (turn : Fin 4) (hL : 2 ≤ piece.context.word.bits.length)
    (hbits : nextPiece.context.word.bits=piece.context.word.bits)
    (a b : StringMove) (ha : a ∈ piece.moves turn) (hb : b ∈ nextPiece.moves turn)
    (hay : 16 ≤ a.1 1) (hby : b.1 1 ≤ 8) : a.1 ≠ pos 0 17 (-7)+b.1 := by
  intro he
  have hpt : plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => plus7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [plus7,Tile.Construction.Passes.Lift.Lift1J.P3,pos,Pi.add_apply,up17] using hh
  have hL' : 2 ≤ nextPiece.context.word.bits.length := by rw [hbits];exact hL
  have hga := (negative_piece_geometry piece p hkind turn hL a ha).1 hay
  have hgb := (negative_piece_geometry nextPiece (!p) hkind' turn hL' b hb).2 hby
  rw [par_flip] at hgb
  rcases hga with ⟨c,x,hx,hax⟩ | haR <;> rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
  · have hc : c.val=d.val → nextPiece.context.word.bits[d.val]=piece.context.word.bits[c.val] := by
      intro hcd;simp only [hbits,hcd]
    rw [hax,hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      _ _ _ _ x z hx hz _ _ hc hpt
  · rw [hbits] at hbR
    rw [hax] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL
        (Tile.Construction.Passes.Tdn.StructJ.par p)
      _ _ c.val c.isLt x hx _ hbR hpt
  · have hd : d.val<piece.context.word.bits.length := by rw [←hbits];exact d.isLt
    rw [hbz] at hpt
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL
        (Tile.Construction.Passes.Tdn.StructJ.par p).flip
      _ _ d.val hd z hz _ haR hpt
  · rw [hbits] at hbR
    exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

theorem negative_adjacent_at_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (hdz : (legAt n bay idx).dz = -7)
    (hphi : phi n bay idx (i+1)=phi n bay idx i+1)
    (hstdA : Tile.Construction.Chain.Footprint.stdBox n
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf a.1))
    (hstdB : Tile.Construction.Chain.Footprint.stdBox n
        (Tile.Construction.Passes.Out.OutgoingFrames.ptOf b.1))
    (p p' : Bool) (hk : NegativeKind p P.context.kind)
    (hk' : NegativeKind p' Q.context.kind)
    (hbits : Q.context.word.bits=P.context.word.bits)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hpa : Tile.Construction.Passes.Out.OutgoingParity.runBit P.context.kind=p := by
    rcases hk with ⟨j,mu,hk⟩ | ⟨j,hk⟩ <;> rw [hk] <;> rfl
  have hpb : Tile.Construction.Passes.Out.OutgoingParity.runBit Q.context.kind=p' := by
    rcases hk' with ⟨j,mu,hk⟩ | ⟨j,hk⟩ <;> rw [hk] <;> rfl
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hpa] at hparA
  rw [hpb,hphi] at hparB
  have hp : p'=!p := hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
  rw [hp] at hk'
  have hf := sameleg_frame hA hB hdz
  have ht : g.turn=f.turn := by rw [hf];rfl
  have hL : 2 ≤ P.context.word.bits.length := by
    rw [hA.2.2.1];exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  intro he
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have he' := place_inj f he
  have hay : a.1 1 ≤ 25 := hstdA.2.2.2.1
  have hby : -1 ≤ b.1 1 := hstdB.2.2.1
  have hy := congrFun he' (1:Fin 3)
  change a.1 1=17+b.1 1 at hy
  exact negative_bits_bands_ne P Q p hk hk' f.turn hL hbits a b ha
    (by simpa only [ht] using hb) (by omega) (by omega) he'

/-- Every original adjacent TDN source pass, including the bay-dependent
source offset. No independent read bit or source-pass premise is needed. -/
theorem tdn_adjacent_at_positions_ne_proof
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.tdn)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  obtain ⟨_,hi,p,hk,hbits⟩ := hca
  obtain ⟨_,hj,p',hk',hbits'⟩ := hcb
  have hstdA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have hstdB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hseg] at hstdA hstdB
  exact negative_adjacent_at_ne hA hB
    (Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hA.1 hseg).2.2
    (by simp only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi,hseg,
        Tile.Construction.Passes.Out.OutgoingEnvelope.passFlips,Nat.add_assoc])
    hstdA hstdB p p' (Or.inr ⟨_,hk⟩) (Or.inr ⟨_,hk'⟩)
    (hbits'.trans hbits.symm) ha hb

end Tile.Construction.Passes.Tdm.ShearedSameLegConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.ShearedSameLegConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity) in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell) in
open Tile.Construction.Chain.LiftOutBox (sx) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells up17) in
open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7) in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.tdn)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn),
    f.place a.1 ≠ g.place b.1 :=
  @Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne_proof
end
