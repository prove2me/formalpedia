-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.LegCrossConsistent.delay_station_native
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:25:18.931192+00:00
-- url     : https://prove2.me/submissions/e073d8d5-8a09-4e4c-b8a5-ae76c941777c

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Delay.Positions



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

/-- Eight original coordinate shapes only: actual read/write bits and
parity, with no control-state, pass, stock or word enumeration. -/
theorem station_native_checked (p : Parity) (b w : Bool) :
    (Tile.Construction.Passes.Delay.Positions.stationPositions p b w).all
      (fun q => decide (Tile.Construction.Passes.Lift.Lift1J.P3 q ∈
          (Tile.Construction.Travel.J.entsT p b w).map
          Tile.Construction.Passes.Lift.Lift1J.Ent.c)) = true := by
  cases p <;> cases b <;> cases w <;> decide

/-- Every original DELAY station position belongs to its actual native
read/write shape. This is a position projection, never tile identification. -/
theorem delay_station_native_proof (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Delay.Station.stationPiece mu p s b).map Prod.fst) :
    Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ (Tile.Construction.Travel.J.entsT p b
        (delta s b).1).map Tile.Construction.Passes.Lift.Lift1J.Ent.c := by
  change q ∈ (Tile.Construction.Passes.Delay.Driver.localMoves mu p s b).map Prod.fst at hq
  rw [Tile.Construction.Passes.Delay.Positions.localMoves_positions] at hq
  exact of_decide_eq_true (List.all_eq_true.mp (station_native_checked p b (delta s b).1) q hq)

open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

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

end Tile.Construction.Passes.Delay.LegCrossConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.LegCrossConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta) in
open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove) in
open Tile.Construction.Travel.AdjacentConsistent (trvCells) in
theorem solution :
    ∀ (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Delay.Station.stationPiece mu p s b).map Prod.fst),
    Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ (Tile.Construction.Travel.J.entsT p b
        (delta s b).1).map Tile.Construction.Passes.Lift.Lift1J.Ent.c :=
  @Tile.Construction.Passes.Delay.LegCrossConsistent.delay_station_native_proof
end
