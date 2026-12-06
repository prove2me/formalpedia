-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:58:36.019512+00:00
-- url     : https://prove2.me/submissions/ad7fe635-a127-42ca-bd4f-94d6750e3473

import Theorems.hex_20.hex_a2.Thm_Tile_Construction_Passes_Delay_StationRoute_throughLo_route
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

end Tile.Construction.Passes.Delay.IndexedRoute



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- The source's fixed 65-point guide never immediately reverses. This is a
bounded geometry check, independent of tile labels and the station stock. -/
theorem guide_no_reverse (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠
      toward (thisPoint i) (nextPoint i) := by
  decide +revert

/-- Consecutive source indices name the same point at their common edge. -/
theorem guide_next_is_successor (i : Fin 63) (hi : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, hi⟩ ∧
    thisPoint i = prevPoint ⟨i.val + 1, hi⟩ := by
  constructor <;> simp [nextPoint, thisPoint, prevPoint] <;> congr 1 <;> omega

/-- Every source guide step is unit axis-aligned, so its two tile faces are
opposite. This finite check covers only the 62 adjacent point pairs. -/
theorem guide_adjacent_opposite (i : Fin 63) (hi : i.val + 1 < 63) :
    (toward (thisPoint i) (nextPoint i)).opposite =
      toward (nextPoint i) (thisPoint i) := by
  decide +revert

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Delay.Guide
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

theorem guide_port_match (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    (Tile.Construction.Passes.Delay.Core.Label.guide μ p next (outgoing i)) =
      .guide μ p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

theorem guide_outgoing_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) =
      some (.guide μ p next (outgoing i)) := by
  simp [guideTile, (Tile.Construction.Passes.Fan.StructuralGuide.guide_no_reverse i).symm]

theorem guide_incoming_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                        (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)) =
      some (.guide μ p next (incoming i)) := by
  simp [guideTile]

theorem guide_successor_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Construction.Passes.Fan.StructuralGuide.toward
            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite) =
      guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) := by
  obtain ⟨hnext, hprev⟩ := Tile.Construction.Passes.Fan.StructuralGuide.guide_next_is_successor i hi
  calc
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Construction.Passes.Fan.StructuralGuide.toward
            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite)
        = guideTile μ p next ⟨i.val + 1, hi⟩
            (Tile.Construction.Passes.Fan.StructuralGuide.toward
                (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint ⟨i.val + 1, hi⟩)
              (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint ⟨i.val + 1, hi⟩)) := by
                rw [Tile.Construction.Passes.Fan.StructuralGuide.guide_adjacent_opposite i hi,
                    hnext, hprev]
    _ = some (.guide μ p next (incoming ⟨i.val + 1, hi⟩)) :=
      guide_incoming_face μ p next ⟨i.val + 1, hi⟩
    _ = some (.guide μ p next (outgoing i)) := by
      exact congrArg some (guide_port_match μ p next i hi).symm
    _ = guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) :=
      (guide_outgoing_face μ p next i).symm

end Tile.Construction.Passes.Delay.Guide



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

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

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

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

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.GuideRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Guide

theorem portCode_incoming (i : Fin 63) : portCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, portCode, hi]
  · simp [incoming, portCode, hi]
    omega

theorem portCode_outgoing (i : Fin 63) : portCode (outgoing i) = i.val + 1 := by
  by_cases hi : i.val + 1 < 63
  · simp [outgoing, portCode, hi]
  · simp [outgoing, portCode, hi]
    omega

theorem guide_receiver_label (μ ν : Mode) (p q : Parity) (s t : DState)
    (j : Fin 63) (e : Direction 3) (g : GuidePort)
    (hf : guideTile μ p s j e = some (.guide ν q t g)) :
    μ = ν ∧ p = q ∧ s = t := by
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem guide_receiver_index (μ : Mode) (p : Parity) (s : DState)
    (i j : Fin 63) (hi : i.val + 1 < 63)
    (hf : guideTile μ p s j (Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite =
      some (.guide μ p s (outgoing i))) : j.val = i.val + 1 := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)
  change guideTile μ p s j d.opposite = _ at hf
  by_cases hin : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint j)
  · rw [hin, guide_incoming_face] at hf
    have h := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode h
    simpa only [portCode_incoming, portCode_outgoing] using hc
  · by_cases hout : d.opposite = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint j)
    · rw [hout, guide_outgoing_face] at hf
      have h := (Label.guide.inj (Option.some.inj hf)).2.2.2
      have hc := congrArg portCode h
      have hj : j = i := by
        apply Fin.ext
        simp only [portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · simp [guideTile, hin, hout] at hf

end Tile.Construction.Passes.Delay.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

theorem guideEdgeLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isGuideEdge l = false) (hg : isGuideEdge g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem guideEdgeLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isGuideEdge l = false)
    (hg : isGuideEdge g = true) : False :=
  guideEdgeLabel_ne l g hl hg (Option.some.inj he)

theorem noGuideEdge_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isGuideEdge g₁ = false) (h₂ : isGuideEdge g₂ = false) :
    NoGuideEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideEdge_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoGuideEdge (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideEdgeLabel_false he rfl hg
      | contradiction

theorem noGuideEdge_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideEdge (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideEdge x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_bridgeStartTile,
      noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile μ .even s b i
    · exact noGuideEdge_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_startSecondTile,
      noGuideEdge_bridgeStartTile, noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile μ .odd s b i
    · exact noGuideEdge_oddTerminal μ .odd s b (a, t) h

theorem noGuideEdge_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideEdge_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEdge t := noGuideEdge_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideEdge_tile2 <;> simp [isGuideEdge]
    · simpa only [hbridge] using noGuideEdge_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedStoreTile μ p s b q t ht

theorem noGuideEdge_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEdge (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction

theorem noGuideEdge_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEdge (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact noGuideEdge_returnTile μ p s b i e g hg he

theorem noGuideEdge_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideEdge t) : NoGuideEdge (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact guideEdgeLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideEdge_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideEdge_tile2 <;> simp [isGuideEdge]

theorem noGuideEdge_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_changedReturnTile μ p s b i
    · apply noGuideEdge_tile2 <;> simp [isGuideEdge]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedReturnTile μ p s b i

theorem noGuideEdge_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGuideEdge_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEdge t := by
      cases p
      · exact noGuideEdge_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideEdge_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideEdge_changedLoTile μ p s b q t ht

theorem noGuideEdge_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEdge (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction

theorem noGuideEdge_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoGuideEdge (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideEdge l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideEdgeLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact guideEdgeLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- An interior guide wire in the station stock can only be received by
the next guide role. The entrance and fork aliases remain distinct cases. -/
theorem station_guide_receiver (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock)
    (hf : t (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite =
        some (.guide μ p s (outgoing i))) :
    t = guideTile μ p s ⟨i.val + 1, hi⟩ := by
  let e := (Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
  have hf' : t e = some (.guide μ p s (.edge ⟨i.val, by omega⟩)) := by
    simpa [e, outgoing, hi] using hf
  obtain ⟨ν, q, u, b, x, hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece, nativeStationPiece, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht') | hg) | hfork
  · obtain ⟨r, _, htile⟩ := List.mem_map.mp hr
    have he : readerTile ν q u b r = t := congrArg Prod.snd htile
    rw [← he] at hf'
    exact False.elim (noGuideEdge_readerTile ν q u b r e _ rfl hf')
  · exact False.elim (noGuideEdge_nativeStorePiece ν q u b (x,t) hs e _ rfl hf')
  · exact False.elim (noGuideEdge_nativeReturnPiece ν q u b (x,t) ht' e _ rfl hf')
  · obtain ⟨j, _, htile⟩ := List.mem_map.mp hg
    have he : guideTile ν q (delta u b).2 j = t := congrArg Prod.snd htile
    rw [← he] at hf ⊢
    obtain ⟨hν, hq, hu⟩ :=
      Tile.Construction.Passes.Delay.StructuralGuideReceivers.guide_receiver_label ν μ q p
          (delta u b).2 s
        j e _ (by simpa [e] using hf)
    subst ν
    subst q
    rw [hu] at hf ⊢
    have hj := Tile.Construction.Passes.Delay.StructuralGuideReceivers.guide_receiver_index μ p s i
        j hi hf
    have hjeq : j = ⟨i.val + 1, hi⟩ := Fin.ext hj
    subst j
    rfl
  · have he : t = forkTile ν q u b := congrArg Prod.snd hfork
    rw [he] at hf'
    exact False.elim (noGuideEdge_forkTile ν q u b e _ rfl hf')

theorem station_guide_fibre (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    stationFamily.fibre (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
      (some (.guide μ p s (outgoing i))) =
        {guideTile μ p s ⟨i.val + 1, hi⟩} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    exact Finset.mem_singleton.mpr (station_guide_receiver μ p s i hi t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨u,b,hs⟩ := hstate
    have hmem : guideTile μ p s ⟨i.val + 1,hi⟩ ∈ stationFamily.stock := by
      apply (mem_stationFamily_stock_iff _).mpr
      let j : Fin 63 := ⟨i.val + 1, hi⟩
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint j
      refine ⟨μ,p,u,b,pos a.1 a.2.1 a.2.2, ?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      rw [← hs]
      exact List.mem_map.mpr ⟨j, by simp, rfl⟩
    refine ⟨hmem, ?_⟩
    rw [guide_successor_face μ p s i hi, guide_outgoing_face]

/-- Release roles cannot emit a private guide edge, so the station fibre
is also the joint operational DELAY fibre. -/
theorem delayFamily_guide_fibre (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    delayFamily.fibre (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
      (some (.guide μ p s (outgoing i))) =
        {guideTile μ p s ⟨i.val + 1, hi⟩} := by
  let e := (Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite
  have hr : routeFamily.fibre e (some (.guide μ p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨ht, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile ν q (keyOf u.val) r = t at he
    rw [← he] at hf
    have hf' : roleTile ν q (keyOf u.val) r e =
        some (.guide μ p s (.edge ⟨i.val, by omega⟩)) := by
      simpa [outgoing, hi] using hf
    exact noGuideEdge_roleTile ν q (keyOf u.val) r e _ rfl hf'
  rw [delayFamily_fibre_union, hr]
  simp only [Finset.union_empty]
  exact station_guide_fibre μ p s hstate i hi

/-- One physical guide successor satisfies the actual canonical route step
over the joint typed DELAY inventory. -/
theorem guide_localStep (S : Tile.ATAM.System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) ∉ occupied)
    (hprev : nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q, guideTile μ p s i),
        Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i),
        (nbr q (Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)),
          guideTile μ p s ⟨i.val + 1, hi⟩)⟩ := by
  let d := Tile.Construction.Passes.Fan.StructuralGuide.toward
    (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
    (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)
  refine ⟨rfl, hnext, ?_, ?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (guideTile μ p s i) d = {guideTile μ p s ⟨i.val + 1, hi⟩}
    have hface : guideTile μ p s i d = some (.guide μ p s (outgoing i)) := by
      simpa [d] using guide_outgoing_face μ p s i
    simp only [indexedIncoming, hface, hpositive, ↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (d.opposite,
        some (.guide μ p s (outgoing i))) t]
    rw [hstock]
    simp only [Prod.fst, Prod.snd]
    rw [← Tile.Construction.Family.Family.mem_fibre, delayFamily_guide_fibre μ p s hstate i hi]
  · intro e he
    by_cases hp : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)
    · subst e
      exact Or.inl hprev
    · right
      simp [indexedIncoming, guideTile, hp, he]

end Tile.Construction.Passes.Delay.StructuralGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralGuideExclusion

open Tile.Construction.Passes.Fan.StructuralGuide

theorem guideIndex_eq (i : Nat) (hi : i < 63) : guideIndex i = ⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

theorem next_position (i : Fin 63) (hi : i.val + 1 < 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (nextPoint i)) =
      guidePos (i.val + 1) := by
  decide +revert

theorem next_vacant (i : Fin 63) (hi : i.val + 1 < 63) :
    guidePos (i.val + 1) ∉ guideOccupied i.val := by
  decide +revert

theorem previous_occupied (i : Fin 63) :
    nbr (guidePos i.val) (toward (thisPoint i) (prevPoint i)) ∈
      guideOccupied i.val := by
  decide +revert

theorem guideOccupied_succ (i : Nat) :
    guideOccupied (i + 1) = insert (guidePos i) (guideOccupied i) := by
  have hr : Finset.range (i + 1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  simp [guideOccupied, hr, Finset.insert_comm]

theorem guide_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied i.val)
      ⟨guideMove μ p s i.val, toward (thisPoint i) (nextPoint i),
        guideMove μ p s (i.val + 1)⟩ := by
  have h := guide_localStep S hstock hpositive μ p s hstate i hi
    (guidePos i.val) (guideOccupied i.val)
    (by rw [next_position i hi]; exact next_vacant i hi)
    (previous_occupied i)
  simpa only [guideMove, guideIndex_eq i.val i.isLt,
    guideIndex_eq (i.val + 1) hi, next_position i hi] using h

theorem guide_range_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hstate : ∃ u b, (delta u b).2 = s)
    (n k : Nat) (hbound : k + n ≤ 63) :
    RouteOK S (canonicalIndex S.tileSet) (guideOccupied k)
      ((List.range' k n).map (guideMove μ p s)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range', RouteOK]
    | succ n =>
      rw [List.range'_succ, List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied k)
        ⟨guideMove μ p s k, out, guideMove μ p s (k + 1)⟩) ∧ _
      constructor
      · have hk : k < 63 := by omega
        have hk1 : k + 1 < 63 := by omega
        exact ⟨_, guide_source_localStep S hstock hpositive μ p s hstate ⟨k,hk⟩ hk1⟩
      · have hb : k + 1 + (n + 1) ≤ 63 := by omega
        have h := ih (k + 1) hb
        simpa only [guideOccupied_succ, List.range'_succ, List.map_cons, guideMove] using h

theorem guidePiece_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (u : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta u b).2) := by
  have h := guide_range_route S hstock hpositive μ p (delta u b).2
    ⟨u,b,rfl⟩ 63 0 (by omega)
  have heq : (List.range' 0 63).map (guideMove μ p (delta u b).2) =
      Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta u b).2 := by
    apply List.ext_getElem
    · simp [Tile.Construction.Passes.Delay.Guide.guidePiece]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range']
      simp [Tile.Construction.Passes.Delay.Guide.guidePiece, guideMove, guidePos,
        guideIndex_eq i (by simpa using h₁)]
  simpa only [heq, guideOccupied, Finset.range_zero, Finset.image_empty,
    Finset.insert_empty] using h

end Tile.Construction.Passes.Delay.GuideRoute



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.Passes.Delay.ReturnIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem nativeReturnPath_eq_chunks (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeReturnPath μ p s b =
      (List.finRange (returnPoints p (delta s b).1).length).flatMap
        (returnChunk μ p s b) := by
  rfl

end Tile.Construction.Passes.Delay.ReturnIndexed



end

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.GuideEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

theorem guideEntranceLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isGuideEntrance l = false) (hg : isGuideEntrance g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem guideEntranceLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isGuideEntrance l = false)
    (hg : isGuideEntrance g = true) : False :=
  guideEntranceLabel_ne l g hl hg (Option.some.inj he)

theorem noGuideEntrance_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isGuideEntrance g₁ = false) (h₂ : isGuideEntrance g₂ = false) :
    NoGuideEntrance (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideEntrance_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoGuideEntrance (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideEntranceLabel_false he rfl hg
      | contradiction

theorem noGuideEntrance_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideEntrance (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideEntrance x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEntrance_startTile, noGuideEntrance_bridgeStartTile,
      noGuideEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEntrance_northRunTile μ .even s b i
    · exact noGuideEntrance_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideEntrance_startTile, noGuideEntrance_startSecondTile,
      noGuideEntrance_bridgeStartTile, noGuideEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEntrance_northRunTile μ .odd s b i
    · exact noGuideEntrance_oddTerminal μ .odd s b (a, t) h

theorem noGuideEntrance_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideEntrance t) :
    NoGuideEntrance (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideEntranceLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideEntrance_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEntrance t := noGuideEntrance_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]
    · simpa only [hbridge] using noGuideEntrance_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEntrance_changedStoreTile μ p s b q t ht

theorem noGuideEntrance_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEntrance (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction

theorem noGuideEntrance_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideEntrance (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideEntranceLabel_false he rfl hg } <;> try contradiction
  exact noGuideEntrance_returnTile μ p s b i e g hg he

theorem noGuideEntrance_changedLoTile_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoGuideEntrance t)
    (g : Label) (hg : isGuideEntrance g = true) :
    changedLoTile μ p s b q t xm ≠ some g := by
  simpa [changedLoTile,xm,xp,zp] using ht xm g hg

theorem noGuideEntrance_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]

theorem noGuideEntrance_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEntrance_changedReturnTile μ p s b i
    · apply noGuideEntrance_tile2 <;> simp [isGuideEntrance]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEntrance_changedReturnTile μ p s b i

theorem noGuideEntrance_nativeReturnPiece_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (g : Label)
    (hg : isGuideEntrance g = true) : x.2 xm ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noGuideEntrance_nativeReturnPath μ p s b x hp xm g hg
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp ht
    have ht : NoGuideEntrance t := by
      cases p
      · exact noGuideEntrance_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideEntrance_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideEntrance_changedLoTile_xm μ p s b q t ht g hg

theorem noGuideEntrance_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideEntrance (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction

theorem noGuideEntrance_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoGuideEntrance (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideEntrance l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideEntranceLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact guideEntranceLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The entrance label selects guide role zero without enumerating all
63 roles; the existing port code separates incoming from outgoing wires. -/
theorem guide_entrance_receiver_index (μ : Mode) (p : Parity)
    (s : DState) (j : Fin 63) (e : Direction 3)
    (hf : guideTile μ p s j e = some (.guide μ p s .entrance)) : j = 0 := by
  simp only [guideTile] at hf
  split_ifs at hf with hin hout
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (incoming j) = 0 at hc
    rw [portCode_incoming] at hc
    exact Fin.ext hc
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (outgoing j) = 0 at hc
    rw [portCode_outgoing] at hc
    omega

/-- The exact full-family guide entrance receiver, for a successor state
actually produced by the DELAY control transition. -/
theorem delayFamily_guide_entrance_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm (some (.guide μ p (delta s b).2 .entrance)) =
      {guideTile μ p (delta s b).2 0} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (((hr | hs) | ht) | hg) | hfork
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        exact False.elim (noGuideEntrance_readerTile ν q u c r xm _ rfl
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noGuideEntrance_nativeStorePiece ν q u c (x,t) hs xm _ rfl hf)
      · exact False.elim (noGuideEntrance_nativeReturnPiece_xm ν q u c (x,t) ht _ rfl hf)
      · obtain ⟨j,_,he⟩ := List.mem_map.mp hg
        have he' : guideTile ν q (delta u c).2 j = t := congrArg Prod.snd he
        rw [←he'] at hf ⊢
        obtain ⟨hν,hq,hs⟩ := guide_receiver_label ν μ q p
          (delta u c).2 (delta s b).2 j xm .entrance hf
        subst ν
        subst q
        rw [hs] at hf ⊢
        rw [guide_entrance_receiver_index μ p (delta s b).2 j xm hf]
      · exact False.elim (noGuideEntrance_forkTile ν q u c xm _ rfl
          ((congrFun (congrArg Prod.snd hfork).symm xm).trans hf))
    · obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile ν q (keyOf u.val) r = t at he
      exact False.elim (noGuideEntrance_roleTile ν q (keyOf u.val) r xm _ rfl
        ((congrFun he xm).trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 0
      refine ⟨μ,p,s,b,pos a.1 a.2.1 a.2.2,?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,by simp,rfl⟩
    · change guideTile μ p (delta s b).2 0
        (Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 0)
          (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint 0)) = _
      rw [guide_incoming_face]
      rfl

theorem lastLoMove_normalized (μ : Mode) (p : Parity) (next : DState) :
    lastLoMove μ p next = (pos 7 1 0,
      tile2 xm (.north μ (.lo p next (loCount p - 1)))
        xp (.guide μ p next .entrance)) := by
  cases p <;> rfl

/-- LO3 forces the first guide tile in the whole operational DELAY family. -/
theorem lo_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hprev : pos 6 1 0 ∈ A) (hvacant : pos 8 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨lastLoMove μ p (delta s b).2,xp,firstGuideMove μ p (delta s b).2⟩ := by
  rw [lastLoMove_normalized]
  refine ⟨?_,hvacant,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · simp only [indexedIncoming,tile2,
      show xp ≠ xm from by decide,↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet)]
    rw [hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.guide μ p (delta s b).2 .entrance)) ↔ _
    rw [←Tile.Construction.Family.Family.mem_fibre,delayFamily_guide_entrance_fibre]
    rfl
  · intro e he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      funext i
      fin_cases i <;> rfl
    · right
      simp [indexedIncoming,tile2,hin,he]

theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre)
        (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Splice guide entrance after the actual last LO cell of either parity. -/
theorem fullGuideEntrancePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preRoute : List (PhysicalMove 3 Label))
    (hsplit : preRoute = preRoute.dropLast ++ [lastLoMove μ p (delta s b).2])
    (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A preRoute)
    (hprev : pos 6 1 0 ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A preRoute.dropLast)
    (hvacant : pos 8 1 0 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
        preRoute.dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A
      (preRoute ++ [firstGuideMove μ p (delta s b).2]) := by
  have hp : RouteOK S (canonicalIndex S.tileSet) A
      (preRoute.dropLast ++ [lastLoMove μ p (delta s b).2]) := by
    rw [←hsplit]
    exact hpre
  have hs := lo_guide_localStep S hstock hpositive μ p s b
    (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A preRoute.dropLast) hprev hvacant
  have h := route_splice S (canonicalIndex S.tileSet) A preRoute.dropLast
    (lastLoMove μ p (delta s b).2) [firstGuideMove μ p (delta s b).2]
    hp ⟨⟨xp,hs⟩,trivial⟩
  have he : preRoute ++ [firstGuideMove μ p (delta s b).2] =
      preRoute.dropLast ++ lastLoMove μ p (delta s b).2 :: [firstGuideMove μ p (delta s b).2] := by
    calc
      _ = (preRoute.dropLast ++ [lastLoMove μ p (delta s b).2]) ++
          [firstGuideMove μ p (delta s b).2] :=
        congrArg (fun xs => xs ++ [firstGuideMove μ p (delta s b).2]) hsplit
      _ = _ := by simp
  rwa [he]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.GuideEntrance



end

-- source: Tile.Construction.Passes.Delay.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

theorem guideForkLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isGuideFork l = false) (hg : isGuideFork g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem guideForkLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isGuideFork l = false)
    (hg : isGuideFork g = true) : False :=
  guideForkLabel_ne l g hl hg (Option.some.inj he)

theorem noGuideFork_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isGuideFork g₁ = false) (h₂ : isGuideFork g₂ = false) :
    NoGuideFork (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noGuideFork_readerTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    NoGuideFork (readerTile μ p s b r) := by
  intro e g hg he
  cases r <;> simp only [readerTile] at he <;>
    split_ifs at he <;> first
      | exact guideForkLabel_false he rfl hg
      | contradiction

theorem noGuideFork_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoGuideFork (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoGuideFork (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoGuideFork x.2 := by
  cases p
  · simp [rawStorePiece, noGuideFork_startTile, noGuideFork_bridgeStartTile,
      noGuideFork_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideFork_northRunTile μ .even s b i
    · exact noGuideFork_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noGuideFork_startTile, noGuideFork_startSecondTile,
      noGuideFork_bridgeStartTile, noGuideFork_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideFork_northRunTile μ .odd s b i
    · exact noGuideFork_oddTerminal μ .odd s b (a, t) h

theorem noGuideFork_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoGuideFork t) :
    NoGuideFork (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact guideForkLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noGuideFork_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideFork t := noGuideFork_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noGuideFork_tile2 <;> simp [isGuideFork]
    · simpa only [hbridge] using noGuideFork_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideFork_changedStoreTile μ p s b q t ht

theorem noGuideFork_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideFork (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
    | contradiction

theorem noGuideFork_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoGuideFork (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact guideForkLabel_false he rfl hg } <;> try contradiction
  exact noGuideFork_returnTile μ p s b i e g hg he

theorem noGuideFork_changedLoTile_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoGuideFork t)
    (g : Label) (hg : isGuideFork g = true) :
    changedLoTile μ p s b q t xm ≠ some g := by
  simpa [changedLoTile,xm,xp,zp] using ht xm g hg

theorem noGuideFork_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noGuideFork_tile2 <;> simp [isGuideFork]

theorem noGuideFork_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoGuideFork x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideFork_changedReturnTile μ p s b i
    · apply noGuideFork_tile2 <;> simp [isGuideFork]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideFork_changedReturnTile μ p s b i

theorem noGuideFork_nativeReturnPiece_xm (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (g : Label)
    (hg : isGuideFork g = true) : x.2 xm ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noGuideFork_nativeReturnPath μ p s b x hp xm g hg
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp ht
    have ht : NoGuideFork t := by
      cases p
      · exact noGuideFork_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noGuideFork_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noGuideFork_changedLoTile_xm μ p s b q t ht g hg

theorem noGuideFork_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoGuideFork (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isGuideFork l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact guideForkLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact guideForkLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- Guide fork ports only occur on the final guide tile's east face, so no
guide tile can be a west-facing receiver of the fork wire. -/
theorem guideTile_no_fork_xm (μ ν : Mode) (p q : Parity)
    (s next : DState) (j : Fin 63) :
    guideTile μ p s j xm ≠ some (.guide ν q next .fork) := by
  intro hf
  obtain ⟨hμ,hp,hs⟩ := guide_receiver_label μ ν p q s next j xm .fork hf
  subst μ
  subst p
  subst s
  simp only [guideTile] at hf
  split_ifs at hf with hin hout
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (incoming j) = 63 at hc
    rw [portCode_incoming] at hc
    omega
  · have he := (Label.guide.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg portCode he
    change portCode (outgoing j) = 63 at hc
    rw [portCode_outgoing] at hc
    have hj : j = 62 := Fin.ext (by omega)
    subst j
    have hd : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62)
        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint 62) = xp := by decide
    rw [hd] at hout
    exact (by decide : xm ≠ xp) hout

theorem fork_receiver (μ ν : Mode) (p q : Parity)
    (s u : DState) (b c : Bool)
    (hf : forkTile ν q u c xm = some (.guide μ p (delta s b).2 .fork)) :
    forkTile ν q u c = forkTile μ p s b := by
  have he : ν = μ ∧ q = p ∧ (delta u c).2 = (delta s b).2 := by
    simpa [forkTile] using hf
  rcases he with ⟨rfl,rfl,hn⟩
  simp [forkTile,hn]

/-- The exact final guide receiver over the complete operational family.
Physical duplicates from transitions sharing a successor state collapse. -/
theorem delayFamily_guide_fork_fibre (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    delayFamily.fibre xm (some (.guide μ p (delta s b).2 .fork)) =
      {forkTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    apply Finset.mem_singleton.mpr
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨ν,q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece,nativeStationPiece,List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (((hr | hs) | ht) | hg) | hfork
      · obtain ⟨r,_,he⟩ := List.mem_map.mp hr
        exact False.elim (noGuideFork_readerTile ν q u c r xm _ rfl
          ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · exact False.elim (noGuideFork_nativeStorePiece ν q u c (x,t) hs xm _ rfl hf)
      · exact False.elim (noGuideFork_nativeReturnPiece_xm ν q u c (x,t) ht _ rfl hf)
      · obtain ⟨j,_,he⟩ := List.mem_map.mp hg
        exact False.elim (guideTile_no_fork_xm ν μ q p (delta u c).2
          (delta s b).2 j ((congrFun (congrArg Prod.snd he) xm).trans hf))
      · have he : t = forkTile ν q u c := congrArg Prod.snd hfork
        rw [he] at hf ⊢
        exact fork_receiver μ ν p q s u b c hf
    · obtain ⟨⟨⟨ν,q,u⟩,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile ν q (keyOf u.val) r = t at he
      exact False.elim (noGuideFork_roleTile ν q (keyOf u.val) r xm _ rfl
        ((congrFun he xm).trans hf))
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      left
      apply (mem_stationFamily_stock_iff _).mpr
      refine ⟨μ,p,s,b,pos 31 1 0,?_⟩
      exact List.mem_append_right _ (by simp)
    · simp [forkTile]

theorem guide_last_tile (μ : Mode) (p : Parity) (next : DState) :
    guideTile μ p next 62 = tile2 xm (.guide μ p next (.edge 61))
      xp (.guide μ p next .fork) := by
  have hc : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62 = (30,1,0) := by decide
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.prevPoint 62 = (29,1,0) := by decide
  have hn : Tile.Construction.Passes.Fan.StructuralGuide.nextPoint 62 = (31,1,0) := by decide
  funext e
  simp [guideTile,hc,hp,hn,incoming,outgoing,tile2,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,xm,xp]
  rfl

/-- The final guide step into the physical fork, using its full-family fibre. -/
theorem guide_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (A : Finset (Position 3)) (hprev : pos 29 1 0 ∈ A)
    (hvacant : pos 31 1 0 ∉ A) :
    LocalStepOK S (canonicalIndex S.tileSet) A
      ⟨lastGuideMove μ p (delta s b).2,xp,forkMove μ p s b⟩ := by
  simp only [lastGuideMove,guide_last_tile]
  refine ⟨?_,hvacant,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · simp only [indexedIncoming,tile2,show xp ≠ xm from by decide,
      ↓reduceIte,hpositive]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet),hstock]
    change (t ∈ delayFamily.stock ∧ t xm =
      some (.guide μ p (delta s b).2 .fork)) ↔ _
    rw [←Tile.Construction.Family.Family.mem_fibre,delayFamily_guide_fork_fibre]
    rfl
  · intro e he
    by_cases hin : e = xm
    · subst e
      left
      convert hprev using 1
      funext i
      fin_cases i <;> rfl
    · right
      simp [indexedIncoming,tile2,hin,he]

/-- Adding occupied blockers preserves a route if its future destinations
avoid the added sites. The first route site is not a future destination. -/
theorem route_union_occupied (S : System 3 Label) (index : PortIndex 3 Label)
    (route : List (PhysicalMove 3 Label)) (B E : Finset (Position 3))
    (hroute : RouteOK S index B route)
    (hfresh : ∀ m ∈ route.tail, m.1 ∉ E) :
    RouteOK S index (B ∪ E) route := by
  induction route generalizing B with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      obtain ⟨⟨out,hstep⟩,htail⟩ := hroute
      constructor
      · refine ⟨out,hstep.1,?_,hstep.2.2.1,?_⟩
        · simp only [Finset.mem_union,not_or]
          exact ⟨hstep.2.1,hfresh next (by simp)⟩
        · intro e he
          rcases hstep.2.2.2 e he with hb | hz
          · exact Or.inl (Finset.mem_union_left _ hb)
          · exact Or.inr hz
      · have h := ih (insert current.1 B) htail
          (by intro m hm; exact hfresh m (by simp only [List.tail_cons]; exact List.mem_cons_of_mem
                                              _ hm))
        simpa only [Finset.insert_union] using h

theorem guidePiece_first (μ : Mode) (p : Parity) (next : DState) :
    [firstGuideMove μ p next] ++ (guidePiece μ p next).drop 1 =
      guidePiece μ p next := by
  have hlen : 0 < (guidePiece μ p next).length := by simp [guidePiece]
  have h := List.drop_eq_getElem_cons hlen
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 0 = (8,1,0) := by decide
  simpa [guidePiece,firstGuideMove,hp] using h.symm

theorem guidePiece_last (μ : Mode) (p : Parity) (next : DState) :
    (guidePiece μ p next).dropLast ++ [lastGuideMove μ p next] =
      guidePiece μ p next := by
  have hlen : (guidePiece μ p next).length = 63 := by simp [guidePiece]
  have hi : 62 < (guidePiece μ p next).length := by omega
  have hd : (guidePiece μ p next).drop 62 = [lastGuideMove μ p next] := by
    rw [List.drop_eq_getElem_cons hi]
    have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62 = (30,1,0) := by decide
    simp [guidePiece,lastGuideMove,hp]
  have hs := List.take_append_drop 62 (guidePiece μ p next)
  rw [hd] at hs
  rw [←hs]
  simp

theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label)) (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre)
        (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Reuse the checked 63-cell guide route in the actual prefix occupancy.
The only new cut condition is vacancy of its remaining destination cells. -/
theorem fullGuidePrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (preLO : List (PhysicalMove 3 Label))
    (hsplit : preLO = preLO.dropLast ++ [lastLoMove μ p (delta s b).2])
    (prior : RouteOK S (canonicalIndex S.tileSet) A
      (preLO ++ [firstGuideMove μ p (delta s b).2]))
    (hfresh : ∀ m ∈ (guidePiece μ p (delta s b).2).drop 1,
      m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast)) :
    RouteOK S (canonicalIndex S.tileSet) A (preLO ++ guidePiece μ p (delta s b).2) := by
  have hg := Tile.Construction.Passes.Delay.GuideRoute.guidePiece_route
    S hstock hpositive μ p s b
  have hext := route_union_occupied S (canonicalIndex S.tileSet)
    (guidePiece μ p (delta s b).2) {pos 7 1 0}
    (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast)) hg
    (by simpa only [List.drop_one] using hfresh)
  have hocc : ({pos 7 1 0} : Finset (Position 3)) ∪
      Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO.dropLast) =
      Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A (preLO) := by
    calc
      _ = Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
          (preLO.dropLast ++ [lastLoMove μ p (delta s b).2]) := by
        cases p <;> simp [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter,List.foldl_append,
            lastLoMove,loMove,loCount]
      _ = _ := congrArg (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A) hsplit.symm
  rw [hocc] at hext
  have hhead := guidePiece_first μ p (delta s b).2
  rw [←hhead] at hext
  have hr := route_splice S (canonicalIndex S.tileSet) A
    (preLO) (firstGuideMove μ p (delta s b).2)
    ((guidePiece μ p (delta s b).2).drop 1) prior hext
  change RouteOK S (canonicalIndex S.tileSet) A
    (preLO ++ guidePiece μ p (delta s b).2)
  rw [←hhead]
  exact hr

theorem fullGuidePrefix_last (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label)) :
    ((preLO ++ guidePiece μ p (delta s b).2)).dropLast ++ [lastGuideMove μ p (delta s b).2] =
      (preLO ++ guidePiece μ p (delta s b).2) := by
  have hs := guidePiece_last μ p (delta s b).2
  have he : (preLO ++ guidePiece μ p (delta s b).2) = preLO ++
      (guidePiece μ p (delta s b).2).dropLast ++
        [lastGuideMove μ p (delta s b).2] := by
    rw [←hs]
    simp [List.append_assoc]
  rw [he]
  simp

theorem mem_occupiedAfter (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A xs ↔ q ∈ A ∨ q ∈
        xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter]
  | cons x xs ih =>
    simpa [Tile.Construction.Passes.Delay.LoRoute.occupiedAfter,ih,Finset.mem_insert,or_assoc,
        or_left_comm,or_comm]
      using ih (insert x.1 A)

/-- The previous guide cell at `(29,1,0)` is already in the actual prefix
before the final guide step; it is not an additional environment premise. -/
theorem guide_penultimate_occupied_parity (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label))
    (A : Finset (Position 3)) :
    pos 29 1 0 ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
        ((preLO ++ guidePiece μ p (delta s b).2)).dropLast := by
  have hlen : 61 < ((guidePiece μ p (delta s b).2).dropLast).length := by
    simp [guidePiece]
  have hm := List.getElem_mem hlen
  have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 61 = (29,1,0) := by decide
  have hm' : (pos 29 1 0,guideTile μ p (delta s b).2 61) ∈
      (guidePiece μ p (delta s b).2).dropLast := by
    simpa [guidePiece,hp] using hm
  rw [mem_occupiedAfter]
  right
  apply List.mem_map.mpr
  refine ⟨(pos 29 1 0,guideTile μ p (delta s b).2 61),?_,rfl⟩
  have hs := guidePiece_last μ p (delta s b).2
  rw [←hs]
  simpa [List.append_assoc] using List.mem_append_right (preLO) hm'

/-- Extend the complete source guide by its fork for either station parity.
The occupied predecessor is derived from guide61 in the accumulated prefix. -/
theorem fullForkPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (preLO : List (PhysicalMove 3 Label)) (A : Finset (Position 3))
    (hguide : RouteOK S (canonicalIndex S.tileSet) A
      (preLO ++ guidePiece μ p (delta s b).2))
    (hvacant : pos 31 1 0 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
      (preLO ++ guidePiece μ p (delta s b).2).dropLast) :
    RouteOK S (canonicalIndex S.tileSet) A
      ((preLO ++ guidePiece μ p (delta s b).2) ++ [forkMove μ p s b]) := by
  have hs := fullGuidePrefix_last μ p s b preLO
  rw [←hs] at hguide
  have hlocal := guide_fork_localStep S hstock hpositive μ p s b
    (Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A
        (preLO ++ guidePiece μ p (delta s b).2).dropLast)
    (guide_penultimate_occupied_parity μ p s b preLO A) hvacant
  have h := route_splice S (canonicalIndex S.tileSet) A
    (preLO ++ guidePiece μ p (delta s b).2).dropLast
    (lastGuideMove μ p (delta s b).2) [forkMove μ p s b]
    hguide ⟨⟨xp,hlocal⟩,trivial⟩
  rw [←hs]
  simpa only [List.append_assoc,List.singleton_append] using h

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.GuideFork



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

theorem positions_avoid_initial (p : Parity) (b w final : Bool) :
    (Tile.Construction.Passes.Delay.Positions.stationPositions p b w).all
      (fun q => decide (q ∉ ({readGuard b,exitGuard final,pos (-1) 1 0} : Finset (Position 3)))) =
          true := by
  cases p <;> cases b <;> cases w <;> cases final <;> decide

/-- Every actual station destination avoids the fixed initial blockers. -/
theorem station_initial_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ wholeStation μ p s b) :
    m.1 ∉ stationInitial μ p s b final := by
  have hp : m.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b (delta s b).1 := by
    rw [←Tile.Construction.Passes.Delay.Positions.localMoves_positions μ p s b]
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    simpa only [wholeStation_template,driver] using hm
  have h := List.all_eq_true.mp (positions_avoid_initial p b (delta s b).1 final) m.1 hp
  simpa [stationInitial,driver,Finset.mem_insert,Finset.mem_union,or_assoc] using h

/-- The actual positioned station is injective before any environment is added. -/
theorem wholeStation_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((wholeStation μ p s b).map Prod.fst).Nodup := by
  rw [wholeStation_template]
  exact Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup μ p s b

/-- Any suffix cell stays vacant after its actual prefix: the source path is
injective and the initial blocker cut excludes that cell. -/
theorem suffix_vacant (A : Finset (Position 3))
    (pre tail : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label)
    (hnd : ((pre ++ tail).map Prod.fst).Nodup) (hm : m ∈ tail) (hA : m.1 ∉ A) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre := by
  induction pre generalizing A with
  | nil => exact hA
  | cons a pre ih =>
    have hn : a.1 ∉ (pre ++ tail).map Prod.fst ∧ ((pre ++ tail).map Prod.fst).Nodup := by
      simpa only [List.cons_append,List.map_cons,List.nodup_cons] using hnd
    apply ih (insert a.1 A) hn.2
    intro hmem
    rcases Finset.mem_insert.mp hmem with he | ha
    · apply hn.1
      rw [←he]
      exact List.mem_map.mpr ⟨m,List.mem_append_right pre hm,rfl⟩
    · exact hA ha

/-- Produce a whole suffix cut from the actual station's position facts. -/
theorem actual_suffix_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (pre tail : List (PhysicalMove 3 Label))
    (hsplit : wholeStation μ p s b = pre ++ tail)
    (m : PhysicalMove 3 Label) (hm : m ∈ tail) :
    m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter (stationInitial μ p s b final)
        pre := by
  apply suffix_vacant _ pre tail m
  · rw [←hsplit]
    exact wholeStation_nodup μ p s b
  · exact hm
  · apply station_initial_vacant μ p s b final m
    rw [hsplit]
    exact List.mem_append_right pre hm

/-- The source return ends in two ordinary placements, for either parity. -/
theorem return_last_two (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ pre, ∃ prev : PhysicalMove 3 Label,
      prev.1 = pos (6 - (loCount p : Int)) 1 0 ∧
      nativeReturnPath μ p s b = pre ++ [prev,
        returnMove μ p s b (lastReturnIndex p (delta s b).1)] := by
  let n := (returnPoints p (delta s b).1).length
  have hn : 2 ≤ n := by
    dsimp [n]
    cases p <;> cases (delta s b).1 <;> decide
  let i : Fin n := ⟨n-2,by omega⟩
  let j := lastReturnIndex p (delta s b).1
  have hi : n-2 < (List.finRange n).length := by simp; omega
  have hj : n-1 < (List.finRange n).length := by simp; omega
  have hd : (List.finRange n).drop (n-2) = [i,j] := by
    rw [List.drop_eq_getElem_cons hi]
    have he : n-2+1=n-1 := by omega
    rw [he,List.drop_eq_getElem_cons hj]
    have he' : n-1+1=n := by omega
    simp [he',i,j,lastReturnIndex,n]
  have hc (k : Fin n) (hk : k = i ∨ k = j) :
      returnChunk μ p s b k = [returnMove μ p s b k] := by
    have hx : crossesDown p (delta s b).1 k = false := by
      rcases hk with rfl | rfl <;> dsimp [i,j,n] <;>
        cases p <;> by_cases hw : (delta s b).1 = true <;>
        simp [crossesDown,lastReturnIndex,returnPoint,successor,
          returnPoints,evenReturnPoints,oddReturnPoints,sourceStoreY,hw]
    simp [returnChunk,hx]
  refine ⟨((List.finRange n).take (n-2)).flatMap (returnChunk μ p s b),
    returnMove μ p s b i,?_,?_⟩
  · dsimp [returnMove,i,n]
    cases p <;> by_cases hw : (delta s b).1 = true <;>
      simp [returnPoint,returnPoints,evenReturnPoints,oddReturnPoints,
        sourceStoreY,hw,northShift,loCount,pos]
  · rw [nativeReturnPath_eq_chunks]
    have he := List.take_append_drop (n-2) (List.finRange n)
    rw [hd] at he
    change (List.finRange n).flatMap _ = _
    rw [←he]
    simp [List.flatMap_append,hc i (Or.inl rfl),hc j (Or.inr rfl),j]

theorem occupied_dropLast_subset (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A xs.dropLast ⊆
        Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A xs := by
  induction xs generalizing A with
  | nil => exact Finset.Subset.refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact Finset.subset_insert x.1 A
    | cons y ys => exact ih (insert x.1 A)

theorem lo_last_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    throughLo μ p s b = (throughLo μ p s b).dropLast ++
      [lastLoMove μ p (delta s b).2] := by
  cases p with
  | even =>
    change throughReturn μ .even s b ++
        [loMove μ .even (delta s b).2 ⟨0, by decide⟩,
         loMove μ .even (delta s b).2 ⟨1, by decide⟩,
         loMove μ .even (delta s b).2 ⟨2, by decide⟩] =
      (throughReturn μ .even s b ++
        [loMove μ .even (delta s b).2 ⟨0, by decide⟩,
         loMove μ .even (delta s b).2 ⟨1, by decide⟩,
         loMove μ .even (delta s b).2 ⟨2, by decide⟩]).dropLast ++
        [loMove μ .even (delta s b).2 ⟨2, by decide⟩]
    simp
  | odd =>
    change throughReturn μ .odd s b ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩] =
      (throughReturn μ .odd s b ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩]).dropLast ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩]
    simp

/-- The complete 63-cell guide is reached from the actual station cut. -/
theorem throughGuide_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughGuide μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := throughLo μ p s b
  have hs := lo_last_split μ p s b
  have hvac : ∀ m ∈ guidePiece μ p (delta s b).2,
      m.1 ∉ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre.dropLast := by
    intro m hm hmem
    apply actual_suffix_vacant μ p s b final pre
      (guidePiece μ p (delta s b).2 ++ [forkMove μ p s b])
      (by simp [wholeStation,throughGuide,pre,List.append_assoc]) m (List.mem_append_left _ hm)
    exact occupied_dropLast_subset A pre hmem
  have hprev : pos 6 1 0 ∈ Tile.Construction.Passes.Delay.LoRoute.occupiedAfter A pre.dropLast := by
    change pos 6 1 0 ∈ Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A pre.dropLast
    rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter]
    right
    apply List.mem_map.mpr
    cases p with
    | even =>
      let a := loMove μ .even (delta s b).2 ⟨0, by decide⟩
      let c := loMove μ .even (delta s b).2 ⟨2, by decide⟩
      let m := loMove μ .even (delta s b).2 ⟨1, by decide⟩
      have hm : m.1 = pos 6 1 0 := by simp [m,loMove,loCount,pos]
      have hpiece : loPiece μ .even (delta s b).2 = [a,m,c] := by rfl
      refine ⟨m, ?_, hm⟩
      change m ∈ (throughReturn μ .even s b ++ loPiece μ .even (delta s b).2).dropLast
      rw [hpiece]
      simp
    | odd =>
      obtain ⟨retPre,prev,hprev,hret⟩ := return_last_two μ .odd s b
      have hp : (returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)).1 = pos 6 1 0 := by
        by_cases hw : (delta s b).1 = true <;>
          simp [returnMove,lastReturnIndex,returnPoint,returnPoints,oddReturnPoints,
            sourceStoreY,hw,northShift,pos]
      let m := loMove μ .odd (delta s b).2 ⟨0, by decide⟩
      have hpiece : loPiece μ .odd (delta s b).2 = [m] := by rfl
      have hmem : ∃ x, (pos 6 1 0,x) ∈ throughReturn μ .odd s b := by
        refine ⟨(returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)).2, ?_⟩
        rw [← hp]
        simp [throughReturn,hret]
      rcases hmem with ⟨x, hx⟩
      refine ⟨(pos 6 1 0, x), ?_, rfl⟩
      change (pos 6 1 0, x) ∈
        (throughReturn μ .odd s b ++ loPiece μ .odd (delta s b).2).dropLast
      rw [hpiece]
      simpa using hx
  have hent := fullGuideEntrancePrefix_route S hstock hpositive μ p s b pre hs A
    (throughLo_route S hstock hpositive μ p s b final) hprev
    (hvac (firstGuideMove μ p (delta s b).2) (by
      apply List.mem_map.mpr
      exact ⟨0,by simp,rfl⟩))
  apply fullGuidePrefix_route S hstock hpositive μ p s b A pre hs hent
  intro m hm
  exact hvac m (List.mem_of_mem_drop hm)

/-- The entire source station, including its fork, satisfies the exact
consumer route at the driver's initial carried and parent blockers. -/
theorem wholeStation_route_proof (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (wholeStation μ p s b) := by
  apply fullForkPrefix_route S hstock hpositive μ p s b (throughLo μ p s b)
    (stationInitial μ p s b final)
    (throughGuide_route S hstock hpositive μ p s b final)
  intro hmem
  have hf := actual_suffix_vacant μ p s b final (throughGuide μ p s b)
    [forkMove μ p s b] rfl (forkMove μ p s b) (by simp)
  apply hf
  exact occupied_dropLast_subset _ (throughGuide μ p s b) hmem

end Tile.Construction.Passes.Delay.StationRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.ReaderRoute in
open Tile.Construction.Passes.Delay.Store in
open Tile.Construction.Passes.Delay.StorePrefix in
open Tile.Construction.Passes.Delay.StoreBridge in
open Tile.Construction.Passes.Delay.StoreCorner in
open Tile.Construction.Passes.Delay.StoreRun in
open Tile.Construction.Passes.Delay.StoreBridge0 in
open Tile.Construction.Passes.Delay.PassRouteRun in
open Tile.Construction.Passes.Delay.Return in
open Tile.Construction.Passes.Delay.ReturnIndexed in
open Tile.Construction.Passes.Delay.ReturnRoute in
open Tile.Construction.Passes.Delay.LoRoute in
open Tile.Construction.Passes.Delay.GuideEntrance in
open Tile.Construction.Passes.Delay.GuideFork in
open Tile.Construction.Passes.Delay.Guide in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.Inventory in
open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard) in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool),
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (wholeStation μ p s b) :=
  @Tile.Construction.Passes.Delay.StationRoute.wholeStation_route_proof
end
