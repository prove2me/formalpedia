-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.GuideCompose.stationPiece_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:27:07.742868+00:00
-- url     : https://prove2.me/submissions/dd5ace89-73b9-46c1-ae8f-a3aed3dffe99

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Theorems.hex_68.hex_f7.Thm_Tile_Construction_Passes_Fan_GuideCompose_reader_store_excursion_return_guide0_route
import Theorems.hex_53.hex_c8.Thm_Tile_Construction_Passes_Fan_StationRoute_guide_fork_route
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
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

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerGuideDisjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide +kernel

theorem storeGuideDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem excursionGuideDisjoint (w : Output) :
    List.Disjoint (excursionPositions w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> decide +kernel

theorem returnGuideDisjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases p <;> cases w <;> decide +kernel

end Tile.Construction.Passes.Fan.Positions



end

-- source: Tile.Construction.Passes.Fan.RouteComposition
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

/-- Extra occupied cells preserve a local step when its next position stays vacant. -/
theorem localStep_enlarge (S : System 3 Label) (index : PortIndex 3 Label)
    (A B : Finset (Position 3)) (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B) (hfresh : row.next.1 ∉ B) :
    LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

/-- A disjoint earlier component may be added to every occupied prefix of a route. -/
theorem route_addOccupied (S : System 3 Label) (index : PortIndex 3 Label)
    (A extra : Finset (Position 3)) (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) : RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

/-- Two route components share one sentinel, which is consumed only by the second. -/
theorem route_splice (S : System 3 Label) (index : PortIndex 3 Label)
    (A : Finset (Position 3)) (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label) (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest =>
      exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

end Tile.Construction.Passes.Fan.RouteComposition



end

-- source: Tile.Construction.Passes.Fan.ReturnLo
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLo

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Exact source Lo suffix after the final guide-face patch. -/
theorem nativeLo_decomposition (p : Parity) (s : State) (b : Bool) :
    ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t)) =
      (List.range (count p)).map (loMove p (nextState s b)) := by
  cases p <;> simp [oddLoTail,evenLoTail,changedLoTile,loMove,loTile,count,List.range_succ,pos]
  all_goals repeat' apply And.intro
  all_goals funext e; simp [changedLoTile,pos,tile2] <;> split_ifs <;> simp_all [xm,xp,zp]

end Tile.Construction.Passes.Fan.ReturnLo



end

-- source: Tile.Construction.Passes.Fan.GuideCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GuideCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ReturnLo

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.RouteOK

open Tile.Construction.Passes.Fan.StationRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The patched Lo row is the final move of the actual native return. -/
theorem nativeReturn_last (p : Parity) (s : State) (b : Bool) :
    nativeReturnPiece p s b =
      (nativeReturnPiece p s b).dropLast ++ [lastLoMove p s b] := by
  rw [nativeReturnPiece,nativeLo_decomposition]
  cases p <;> simp [count,lastLoMove,List.range_succ,
    List.append_assoc]

theorem mem_occupiedAfter_iff (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.mem_cons,Finset.mem_insert]
    tauto

theorem prefix_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ prefixOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ Tile.Construction.Passes.Fan.Positions.readerPositions b ∨
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 ∨
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) ∨
            q ∈ (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p
                (output s b).1).dropLast := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions,List.map_dropLast,
    Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  tauto

theorem full_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ fullOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ Tile.Construction.Passes.Fan.Positions.readerPositions b ∨
        q ∈ Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b (output s b).1 ∨
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) ∨
            q ∈ Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p (output s b).1 := by
  simp only [fullOccupied,nativeStationPiece,mem_occupiedAfter_iff,
    List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions,
        Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  tauto

theorem initial_guide_disjoint (b : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0],
      q ∉ readerInitial b := by
  have h : (Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0]).all
      (fun q => decide (q ∉ readerInitial b)) = true := by
    cases b <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_positions (p : Parity) (s : State) (b : Bool) :
    ((guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)]).map Prod.fst) =
      Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0] := by
  rfl

theorem guideFork_fresh_native (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)],
      m.1 ∉ fullOccupied p s b := by
  intro m hm hp
  have hg : m.1 ∈ Tile.Construction.Passes.Fan.Positions.guidePositions ++ [pos 31 1 0] := by
    rw [← guideFork_positions p s b]
    exact List.mem_map_of_mem hm
  rw [full_mem_iff] at hp
  rcases hp with hi | h
  · exact initial_guide_disjoint b m.1 hg hi
  · rcases h with hr | h
    · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerGuideDisjoint b))
        hr hg
    · rcases h with hs | h
      · exact (List.disjoint_left.mp
          (Tile.Construction.Passes.Fan.Positions.storeGuideDisjoint p b (output s b))) hs hg
      · rcases h with he | ht
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.excursionGuideDisjoint (output s b))) he hg
        · exact (List.disjoint_left.mp
            (Tile.Construction.Passes.Fan.Positions.returnGuideDisjoint p (output s b).1)) ht hg

theorem lastLo_in_full (p : Parity) (s : State) (b : Bool) :
    pos 7 1 0 ∈ fullOccupied p s b := by
  have hl : (lastLoMove p s b).1 = pos 7 1 0 := by
    cases p <;> simp [lastLoMove,loMove]
  rw [← hl,full_mem_iff]
  right; right; right; right
  rw [← Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
  apply List.mem_map_of_mem
  have hh := nativeReturn_last p s b
  rw [hh]
  simp

theorem guide_head (p : Parity) (q : State) :
    guidePiece p q = (guidePos 0,guideTile p q 0) :: (guidePiece p q).drop 1 := by
  have hn : 0 < (guidePiece p q).length := by simp [guidePiece]
  have hh : (guidePiece p q)[0] = (guidePos 0,guideTile p q 0) := by
    simp [guidePiece,guidePos,guideIndex]
  cases he : guidePiece p q with
  | nil => simp [he] at hn
  | cons x xs =>
    have hx : x = (guidePos 0,guideTile p q 0) := by simpa [he] using hh
    subst x
    simp

/-- The complete source station route ends at the decision fork sentinel. -/
theorem stationPiece_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b) (stationPiece p s b) := by
  let sentinel : PhysicalMove 3 Label :=
    (guidePos 0,guideTile p (nextState s b) 0)
  have hpre := reader_store_excursion_return_guide0_route S hstock hpos p s b
  have hbase := guide_fork_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 7 1 0} (fullOccupied p s b)
    (guidePiece p (nextState s b) ++ [(pos 31 1 0,forkTile p s b)])
    hbase (guideFork_fresh_native p s b)
  have hsub : {pos 7 1 0} ⊆ fullOccupied p s b := by
    exact Finset.singleton_subset_iff.mpr (lastLo_in_full p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [guide_head] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (nativeStationPiece p s b) sentinel
    ((guidePiece p (nextState s b)).drop 1 ++ [(pos 31 1 0,forkTile p s b)])
    (by simpa only [nativeStationPiece,sentinel,List.append_assoc] using hpre)
    (by simpa only [fullOccupied,sentinel,List.cons_append] using hext)
  have hshape : stationPiece p s b = nativeStationPiece p s b ++
      sentinel :: ((guidePiece p (nextState s b)).drop 1 ++
        [(pos 31 1 0,forkTile p s b)]) := by
    unfold stationPiece
    conv => lhs; rw [guide_head]
    simp only [sentinel,List.append_assoc,List.cons_append]
  rw [hshape]
  exact h

end Tile.Construction.Passes.Fan.GuideCompose



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.GuideCompose in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralReader in
open Tile.Construction.Passes.Fan.ReaderJoint in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.StructuralReturn in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.StructuralGuide in
open Tile.Construction.Passes.Fan.StationRoute in
open Tile.Construction.Passes.Fan.RouteComposition in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b) (stationPiece p s b) :=
  @Tile.Construction.Passes.Fan.GuideCompose.stationPiece_route_proof
end
