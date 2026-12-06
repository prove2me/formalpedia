-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.GuideCompose.reader_store_excursion_return_guide0_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:58:39.276439+00:00
-- url     : https://prove2.me/submissions/9f8cc2ee-d90f-4eb8-9903-3dbc09f01044

import Theorems.hex_0d.hex_40.Thm_Tile_Construction_Passes_Fan_ReturnRoute_nativeReturnPiece_route
import Theorems.hex_d8.hex_03.Thm_Tile_Construction_Passes_Fan_ExcursionCompose_reader_store_excursion_route
import Theorems.hex_ca.hex_32.Thm_Tile_Construction_Passes_Fan_GuideCompose_return_guide_prefix_localStep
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

theorem readerReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem storeReturnDisjoint (p : Parity) (b : Bool) (w : Output) :
    List.Disjoint (nativeStorePositions p b w.1) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> cases b <;> decide +kernel

theorem excursionReturnDisjoint (p : Parity) (w : Output) :
    List.Disjoint (excursionPositions w) (nativeReturnPositions p w.1) := by
  apply disjoint_of_all
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases p <;> decide +kernel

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

-- source: Tile.Construction.Passes.Fan.ExcursionRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The sentinel position is the actual shifted first return vertex. -/
theorem firstReturn_position (p : Parity) (s : State) (b : Bool) :
    (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p (output s b).1
        (firstReturnIndex p s b)
     northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY (output s b).1)
       (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY (output s b).1) 0 := by
  have h : ∀ (q : Parity) (w : Bool)
      (h : 0 < (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints q w).length),
      (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint q w ⟨0,h⟩
       northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w)
         (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY w) 0 := by
    decide
  exact h p (output s b).1 _

end Tile.Construction.Passes.Fan.ExcursionRoute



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

-- source: Tile.Construction.Passes.Fan.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Exact original flatMap grammar, with no route reconstruction or table adapter. -/
theorem nativePath_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeReturnPath p s b =
      (List.finRange (returnPoints p (output s b).1).length).flatMap (expanded p s b) := rfl

end Tile.Construction.Passes.Fan.ReturnRoute



end

-- source: Tile.Construction.Passes.Fan.ReturnCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.Construction.Passes.Fan.ReturnRoute

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.ExcursionCompose

theorem first_crossesDown_false (p : Parity) (s : State) (b : Bool) :
    crossesDown p (output s b).1 (firstReturnIndex p s b) = false := by
  have h : ∀ (q : Parity) (w : Bool),
      crossesDown q w ⟨0,return_length_pos q w⟩ = false := by
    intro q w
    cases q <;> cases w <;> decide
  exact h p (output s b).1

/-- The native return starts with precisely the sentinel checked by the
excursion route. -/
theorem nativeReturn_head (p : Parity) (s : State) (b : Bool) :
    nativeReturnPiece p s b =
      (pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b)) ::
        (nativeReturnPiece p s b).drop 1 := by
  let first : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  let n := (returnPoints p (output s b).1).length
  have hnn : List.finRange n ≠ [] := by
    have hp := return_length_pos p (output s b).1
    simp only [List.ne_nil_iff_length_pos,List.length_finRange]
    exact hp
  have hfin : List.finRange n = firstReturnIndex p s b :: (List.finRange n).drop 1 := by
    have hh : (List.finRange n).head hnn = firstReturnIndex p s b := by
      rw [List.head_eq_getElem]
      apply Fin.ext
      simp [firstReturnIndex]
    have hs := (List.cons_head_tail hnn).symm
    rw [hh] at hs
    simpa only [List.drop_one] using hs
  have hpath : nativeReturnPath p s b = first ::
      ((List.finRange n).drop 1).flatMap (expanded p s b) := by
    rw [nativePath_decomposition]
    change (List.finRange n).flatMap (expanded p s b) = _
    conv => lhs; rw [hfin]
    rw [List.flatMap_cons,expanded,first_crossesDown_false]
    simp only [Bool.false_eq_true,↓reduceIte,List.singleton_append]
    have hp := firstReturn_position p s b
    have hm : Tile.Construction.Passes.Fan.ReturnInternal.move p s b (firstReturnIndex p s b) = first := by
      apply Prod.ext
      · exact hp
      · rfl
    rw [hm]
  have hh : nativeReturnPiece p s b = first ::
      (((List.finRange n).drop 1).flatMap (expanded p s b) ++
        ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
          (q,changedLoTile p s b q t))) := by
    unfold nativeReturnPiece
    rw [hpath]
    rfl
  rw [hh]
  rfl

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
          q ∈ Tile.Construction.Passes.Fan.Positions.excursionPositions (output s b) := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst =
      Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
  rw [hr,Tile.Construction.Passes.Fan.Positions.nativeStore_positions,
    Tile.Construction.Passes.Fan.Positions.excursion_positions]
  tauto

theorem parent_in_excursion (w : Output) :
    Tile.Construction.Passes.Fan.ReturnRoute.parent w.1 ∈
        Tile.Construction.Passes.Fan.Positions.excursionPositions w := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem parent_in_prefix (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Fan.ReturnRoute.parent (output s b).1 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  exact Or.inr (Or.inr (Or.inr (parent_in_excursion (output s b))))

theorem initial_return_disjoint (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w,
      q ∉ readerInitial b := by
  have h : (Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).all
      (fun q => decide (q ∉ readerInitial b)) = true := by
    cases p <;> cases b <;> cases w <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem return_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPiece p s b, m.1 ∉ prefixOccupied p s b := by
  intro m hm hp
  have hpos : m.1 ∈ Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p
      (output s b).1 := by
    rw [← Tile.Construction.Passes.Fan.Positions.nativeReturn_positions]
    exact List.mem_map_of_mem hm
  rw [prefix_mem_iff] at hp
  rcases hp with hi | hp
  · exact initial_return_disjoint p b (output s b).1 m.1 hpos hi
  · rcases hp with hr | hp
    · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.readerReturnDisjoint p b
        (output s b))) hr hpos
    · rcases hp with hs | he
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.storeReturnDisjoint p b
          (output s b))) hs hpos
      · exact (List.disjoint_left.mp (Tile.Construction.Passes.Fan.Positions.excursionReturnDisjoint
          p (output s b))) he hpos

/-- The source reader, store, excursion, and native return form one route. -/
theorem reader_store_excursion_return_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        nativeReturnPiece p s b) := by
  let first : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  have hpre := reader_store_excursion_route S hstock hpos p s b
  have hbase := nativeReturnPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {Tile.Construction.Passes.Fan.ReturnRoute.parent (output s b).1} (prefixOccupied p s b)
    (nativeReturnPiece p s b) hbase (return_fresh_prefix p s b)
  have hsub : {Tile.Construction.Passes.Fan.ReturnRoute.parent (output s b).1} ⊆
      prefixOccupied p s b := by
    exact Finset.singleton_subset_iff.mpr (parent_in_prefix p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [nativeReturn_head] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b)
    first ((nativeReturnPiece p s b).drop 1)
    (by simpa only [first,List.append_assoc] using hpre)
    (by simpa only [prefixOccupied,first,List.append_assoc] using hext)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      nativeReturnPiece p s b =
      readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        first :: (nativeReturnPiece p s b).drop 1 := by
    conv => lhs; rw [nativeReturn_head]
  rw [hshape]
  simpa only [List.append_assoc] using h

end Tile.Construction.Passes.Fan.ReturnCompose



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

open Tile.Construction.Passes.Fan.ReturnCompose

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The patched Lo row is the final move of the actual native return. -/
theorem nativeReturn_last (p : Parity) (s : State) (b : Bool) :
    nativeReturnPiece p s b =
      (nativeReturnPiece p s b).dropLast ++ [lastLoMove p s b] := by
  rw [nativeReturnPiece,nativeLo_decomposition]
  cases p <;> simp [count,lastLoMove,List.range_succ,
    List.append_assoc]

/-- The first guide cell extends the actual native return route. -/
theorem reader_store_excursion_return_guide0_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        nativeReturnPiece p s b ++
          [(guidePos 0,guideTile p (nextState s b) 0)]) := by
  let sentinel : PhysicalMove 3 Label :=
    (guidePos 0,guideTile p (nextState s b) 0)
  have hh := reader_store_excursion_return_route S hstock hpos p s b
  rw [nativeReturn_last] at hh
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      ((readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        (nativeReturnPiece p s b).dropLast) ++ [lastLoMove p s b]) := by
    simpa only [List.append_assoc] using hh
  have hpost : RouteOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      [lastLoMove p s b,sentinel] := by
    exact ⟨⟨xp,return_guide_prefix_localStep S hstock hpos p s b⟩,trivial⟩
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      (nativeReturnPiece p s b).dropLast)
    (lastLoMove p s b) [sentinel]
    hpre (by simpa only [prefixOccupied] using hpost)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      nativeReturnPiece p s b ++ [sentinel] =
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        (nativeReturnPiece p s b).dropLast) ++ lastLoMove p s b :: [sentinel] := by
    conv => lhs; rw [nativeReturn_last]
    simp only [List.append_assoc,List.singleton_append]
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
open Tile.Construction.Passes.Fan.RouteOK in
open Tile.Construction.Passes.Fan.StationRoute in
open Tile.Construction.Passes.Fan.RouteComposition in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        nativeReturnPiece p s b ++
          [(guidePos 0,guideTile p (nextState s b) 0)]) :=
  @Tile.Construction.Passes.Fan.GuideCompose.reader_store_excursion_return_guide0_route_proof
end
