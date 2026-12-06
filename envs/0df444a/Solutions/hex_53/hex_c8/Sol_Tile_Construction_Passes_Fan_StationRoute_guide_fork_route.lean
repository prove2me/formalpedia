-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.StationRoute.guide_fork_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:01:33.861952+00:00
-- url     : https://prove2.me/submissions/961d8efb-bdd5-4f8e-a360-21395da1fde1

import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_ed.hex_8e.Def_Tile_Construction_Passes_Fan_RouteOK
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
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A blank face admits nothing.** -/
theorem incomingTiles_of_blank {S : System d Label}
    {u : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro t _
  simp only [GluePhysics.interactionLaw, h]
  cases ht : t e.opposite <;> simp [GluePhysics.bond]

end ATAM

end Tile



end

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

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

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

/-- The port exposed by guide tile `i` is the port received by tile `i+1`.
This equality depends on source edge indexing, not a tile-table lookup. -/
theorem guide_port_match (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (.guide p next (outgoing i) : Label) =
      .guide p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

/-- The source's fixed 65-point guide never immediately reverses. This is a
bounded geometry check, independent of tile labels and the station stock. -/
theorem guide_no_reverse (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠
      toward (thisPoint i) (nextPoint i) := by
  decide +revert

/-- The tile's outgoing physical face carries its source edge label. -/
theorem guide_outgoing_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (nextPoint i)) =
      some (.guide p next (outgoing i)) := by
  simp [guideTile, (guide_no_reverse i).symm]

/-- The next tile exposes the same label on its incoming physical face. -/
theorem guide_incoming_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (prevPoint i)) =
      some (.guide p next (incoming i)) := by
  simp [guideTile]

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

/-- The physical guide successor reads the preceding tile's exact outgoing
port on the opposite face. -/
theorem guide_successor_face (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    guideTile p next ⟨i.val + 1, hi⟩
        ((toward (thisPoint i) (nextPoint i)).opposite) =
      guideTile p next i (toward (thisPoint i) (nextPoint i)) := by
  obtain ⟨hnext, hprev⟩ := guide_next_is_successor i hi
  calc
    guideTile p next ⟨i.val + 1, hi⟩
        ((toward (thisPoint i) (nextPoint i)).opposite)
        = guideTile p next ⟨i.val + 1, hi⟩
            (toward (thisPoint ⟨i.val + 1, hi⟩)
              (prevPoint ⟨i.val + 1, hi⟩)) := by
                rw [guide_adjacent_opposite i hi, hnext, hprev]
    _ = some (.guide p next (incoming ⟨i.val + 1, hi⟩)) :=
      guide_incoming_face p next ⟨i.val + 1, hi⟩
    _ = some (.guide p next (outgoing i)) := by
      exact congrArg some (guide_port_match p next i hi).symm
    _ = guideTile p next i (toward (thisPoint i) (nextPoint i)) :=
      (guide_outgoing_face p next i).symm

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

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (nextState s b) .fork) := by
  rfl

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

theorem noLaunch_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q, g₁ ≠ .bfLaunch q)
    (h₂ : ∀ q, g₂ ≠ .bfLaunch q) :
    NoLaunch (tile2 d₁ g₁ d₂ g₂) := by
  intro e q
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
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

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Fan.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoLaunch (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noLaunch_tile2
  · intro q; simp
  · intro q; simp

theorem noLaunch_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLaunch x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noLaunch_north_tile2 _ _ _ _

end Tile.Construction.Passes.Fan.StructuralLaunchStoreReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralWestReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

end Tile.Construction.Passes.Fan.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noGuideEdge_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st k, g₁ ≠ .guide q st (.edge k)) (h₂ : ∀ q st k, g₂ ≠ .guide q st (.edge k)) :
    NoGuideEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st k
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noGuideEdge_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoGuideEdge (readerTile p s b r) := by
  intro e q st k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noGuideEdge_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideEdge (excursionTile p s b i) := by
  intro e q st k
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noGuideEdge_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoGuideEdge x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noGuideEdge_readerTile p s b r

theorem noGuideEdge_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoGuideEdge x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGuideEdge_excursionTile p s b i

theorem noGuideEdge_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoGuideEdge (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noGuideEdge_tile2
  · intro q st k; simp
  · intro q st k; simp

theorem noGuideEdge_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (startTile p s b) := by
  cases p <;> exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (startSecondTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (bridgeStartTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (northCornerTile p s b) := by
  exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideEdge (northRunTile p s b i) := by
  exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideEdge x.2 := by
  cases p
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_bridgeStartTile,
      noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile false s b i
    · exact noGuideEdge_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noGuideEdge_startTile, noGuideEdge_startSecondTile,
      noGuideEdge_bridgeStartTile, noGuideEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGuideEdge_northRunTile true s b i
    · exact noGuideEdge_oddTerminal true s b (a, t) h

theorem noGuideEdge_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEdge (returnTile p s b i) := by
  intro e q st k
  simp only [returnTile]
  split_ifs <;> simp

theorem noGuideEdge_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedStoreTile p s b q t) := by
  intro e r st k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st k

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the guide internal-edge label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noGuideEdge_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGuideEdge t := noGuideEdge_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_north_tile2 _ _ _ _
    · simpa only [hbridge] using noGuideEdge_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedStoreTile p s b q t ht

theorem noGuideEdge_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideEdge (changedReturnTile p s b i) := by
  intro e q st k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noGuideEdge_returnTile p s b i e q st k

theorem noGuideEdge_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGuideEdge t) :
    NoGuideEdge (changedLoTile p s b q t) := by
  intro e r st k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st k

theorem noGuideEdge_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noGuideEdge_north_tile2 _ _ _ _

theorem noGuideEdge_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noGuideEdge_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the guide internal-edge label on every face. -/
theorem noGuideEdge_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGuideEdge_changedReturnTile p s b i
    · exact noGuideEdge_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGuideEdge_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude guide internal-edge on every face. -/
theorem noGuideEdge_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGuideEdge_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideEdge t := by
      cases p
      · exact noGuideEdge_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noGuideEdge_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noGuideEdge_changedLoTile p s b q t ht

theorem noGuideEdge_forkTile (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (forkTile p s b) := by
  intro e q st k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

/-- Reader, native store, excursion, and return patches can hand off through
`guide.entrance`, but none owns an indexed interior guide edge. The guide
tiles are outside this native piece and are treated by the joint receiver. -/
theorem nativeStationPiece_noGuideEdge (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoGuideEdge x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noGuideEdge_readerPiece p s b x hreader
  · exact noGuideEdge_nativeStorePiece p s b x hstore
  · exact noGuideEdge_excursionPiece p s b x hexcursion
  · exact noGuideEdge_nativeReturnPiece p s b x hreturn

/-- The fork uses the guide exit label, never an indexed interior edge. -/
theorem forkTile_noGuideEdge (p : Parity) (s : State) (b : Bool) :
    NoGuideEdge (forkTile p s b) :=
  noGuideEdge_forkTile p s b

end Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

theorem portCode_incoming (i : Fin 63) : portCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming,portCode,hi]
  · simp [incoming,portCode,hi]
    omega

theorem portCode_outgoing (i : Fin 63) : portCode (outgoing i) = i.val + 1 := by
  by_cases hi : i.val + 1 < 63
  · simp [outgoing,portCode,hi]
  · simp [outgoing,portCode,hi]
    omega

/-- Every nonblank guide face retains its parity and semantic next state.
This is the decoder needed when stations contribute duplicate guide roles
to their joint stock. -/
theorem guide_receiver_label (q p : Parity) (u s : State)
    (j : Fin 63) (e : Direction 3) (g : GuidePort)
    (hf : guideTile q u j e = some (.guide p s g)) : q = p ∧ u = s := by
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩
  · have h := Label.guide.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1⟩

/-- An edge receiver's incoming index is the producer index plus one. A
tile carrying the same label on its outgoing face cannot receive itself
across the opposite face. -/
theorem guide_receiver_index (p : Parity) (s : State)
    (i j : Fin 63) (hi : i.val + 1 < 63)
    (hf : guideTile p s j (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide p s (outgoing i))) : j.val = i.val + 1 := by
  let d := toward (thisPoint i) (nextPoint i)
  change guideTile p s j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (thisPoint j) (prevPoint j)
  · rw [hin,guide_incoming_face] at hf
    have h := (Label.guide.inj (Option.some.inj hf)).2.2
    have hc := congrArg portCode h
    simpa only [portCode_incoming,portCode_outgoing] using hc
  · by_cases hout : d.opposite = toward (thisPoint j) (nextPoint j)
    · rw [hout,guide_outgoing_face] at hf
      have h := (Label.guide.inj (Option.some.inj hf)).2.2
      have hc := congrArg portCode h
      have hj : j = i := by
        apply Fin.ext
        simp only [portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · simp [guideTile,hin,hout] at hf

end Tile.Construction.Passes.Fan.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchStation

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

/-- Every semantic release-route role excludes the guide's indexed interior
edge on every physical face. Serial roles inherit this from their three
source label constructors; the connector roles have only explicit ports. -/
theorem roleTile_noGuideEdge (p : Parity) (r : Role) :
    NoGuideEdge (roleTile p r) := by
  intro e q st k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.guide q st (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.guide q st (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.guide q st (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      simp only [roleTile, headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
              (.route p .upperStart) (fun j => .route p (.headEdge j))
              none i (.guide q st (.edge k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.guide q st (.edge k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

end Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralInventory

end Tile.Construction.Passes.Fan.StructuralCanonicalInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralWestReceivers

open Tile.Construction.Passes.Fan.StructuralWestExclusion

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

end Tile.Construction.Passes.Fan.StructuralWestJoint

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralRouteGuideExclusion

open Tile.ATAM

/-- A station receiver of an interior guide edge must be the next guide
role; its reader/store/return and fork components carry no private edge. -/
theorem station_guide_receiver (p : Parity) (s : State) (i : Fin 63)
    (hi : i.val + 1 < 63) (t : PhysicalTile 3 Label)
    (ht : t ∈ stationFamily.stock)
    (hf : t (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide p s (outgoing i))) :
    t = guideTile p s ⟨i.val + 1,hi⟩ := by
  let e := (toward (thisPoint i) (nextPoint i)).opposite
  have hf' : t e = some (.guide p s (.edge ⟨i.val,by omega⟩)) := by
    simpa [e,outgoing,hi] using hf
  obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim
        (nativeStationPiece_noGuideEdge q u b (x,t) hnative e p s _ hf')
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have htile : guideTile q (nextState u b) j = t := congrArg Prod.snd hj
      rw [← htile] at hf ⊢
      obtain ⟨hq,hs⟩ := guide_receiver_label q p (nextState u b) s j _ _ hf
      subst q
      rw [hs] at hf ⊢
      have hv := guide_receiver_index p s i j hi hf
      have he : j = ⟨i.val + 1,hi⟩ := Fin.ext hv
      subst j
      rfl
  · have htile : t = forkTile q u b := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [htile] at hf'
    exact False.elim (forkTile_noGuideEdge q u b e p s _ hf')

/-- The next-state witness comes from the actual source transition. It
prevents adding guides for controls which no station can produce. -/
theorem station_guide_fibre (p : Parity) (s : State)
    (hstate : ∃ u b, nextState u b = s) (i : Fin 63) (hi : i.val + 1 < 63) :
    stationFamily.fibre (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide p s (outgoing i))) = {guideTile p s ⟨i.val + 1,hi⟩} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_guide_receiver p s i hi t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    obtain ⟨u,b,hs⟩ := hstate
    have hmem : guideTile p s ⟨i.val + 1,hi⟩ ∈ stationFamily.stock := by
      apply (mem_stationFamily_stock_iff _).mpr
      let j : Fin 63 := ⟨i.val + 1,hi⟩
      let a := thisPoint j
      refine ⟨p,u,b,pos a.1 a.2.1 a.2.2,?_⟩
      apply List.mem_append_left
      apply List.mem_append_right
      rw [← hs]
      exact List.mem_map.mpr ⟨j,by simp,rfl⟩
    refine ⟨hmem,?_⟩
    rw [guide_successor_face p s i hi,guide_outgoing_face]

/-- Release roles and shared BF launchers cannot receive a private guide
edge, so the station singleton is the joint native FAN singleton. -/
theorem canonical_guide_fibre (p : Parity) (s : State)
    (hstate : ∃ u b, nextState u b = s) (i : Fin 63) (hi : i.val + 1 < 63) :
    canonicalFanFamily.fibre (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide p s (outgoing i))) = {guideTile p s ⟨i.val + 1,hi⟩} := by
  let e := (toward (thisPoint i) (nextPoint i)).opposite
  have hr : routeRoleFamily.fibre e (some (.guide p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    have hf' : roleTile q r e = some (.guide p s (.edge ⟨i.val,by omega⟩)) := by
      simpa [outgoing,hi] using hf
    exact roleTile_noGuideEdge q r e p s _ hf'
  have hb : bfLauncherFamily.fibre e (some (.guide p s (outgoing i))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e (some (.guide p s (outgoing i))) ∪
    routeRoleFamily.fibre e (some (.guide p s (outgoing i)))) ∪
    bfLauncherFamily.fibre e (some (.guide p s (outgoing i))) = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_guide_fibre p s hstate i hi

/-- The per-phase guide receiver law uses the joint stock generated by the
same station and release grammar. Full-U4 and spelling transport remain
separate boundaries. -/
theorem mem_guide_receivers_iff (S : Tile.ATAM.System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (guideTile p s i)
      (toward (thisPoint i) (nextPoint i)) ↔ t = guideTile p s ⟨i.val + 1,hi⟩ := by
  have hf := canonical_guide_fibre p s hstate i hi
  rw [Tile.ATAM.mem_incomingTiles,guide_outgoing_face]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (toward (thisPoint i) (nextPoint i)).opposite =
        some (.guide p s (outgoing i)) := by
      rw [hg,Option.some.inj he]
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr
      ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre
        (toward (thisPoint i) (nextPoint i)).opposite
        (some (.guide p s (outgoing i))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p s (outgoing i),hface,rfl,hpos _⟩

/-- An interior guide phase has one outgoing receiver; its incoming face
meets the placed predecessor, and all remaining faces are blank. Actual
source positions are handled by the route geometry. -/
theorem guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (thisPoint i) (nextPoint i)) ∉ occupied)
    (hprev : nbr q (toward (thisPoint i) (prevPoint i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,guideTile p s i),toward (thisPoint i) (nextPoint i),
        (nbr q (toward (thisPoint i) (nextPoint i)),guideTile p s ⟨i.val + 1,hi⟩)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_guide_receivers_iff S hstock hpos p s hstate i hi t).trans
      Finset.mem_singleton.symm
  · intro e he
    by_cases hp : e = toward (thisPoint i) (prevPoint i)
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [guideTile,hp,he])

end Tile.Construction.Passes.Fan.StructuralGuideJoint



end

-- source: Tile.Construction.Passes.Fan.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteOK

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralGuideJoint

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

/-- Each actual guide edge satisfies the canonical FAN local step check,
with source coordinates and prefix occupancy discharged from the polyline. -/
theorem guide_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (hstate : ∃ u b, nextState u b = s)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied i.val)
      ⟨guideMove p s i.val, toward (thisPoint i) (nextPoint i),
        guideMove p s (i.val + 1)⟩ := by
  have h := guide_localStep S hstock hpos p s hstate i hi
    (guidePos i.val) (guideOccupied i.val)
    (by rw [next_position i hi]; exact next_vacant i hi)
    (previous_occupied i)
  simpa only [guideMove, guideIndex_eq i.val i.isLt,
    guideIndex_eq (i.val + 1) hi, next_position i hi] using h

end Tile.Construction.Passes.Fan.RouteOK



end

-- source: Tile.Construction.Passes.Fan.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.RouteOK

theorem noForkXm_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s, g₁ ≠ .guide p s .fork)
    (h₂ : ∀ p s, g₂ ≠ .guide p s .fork) :
    NoGuideForkXm (tile2 d₁ g₁ d₂ g₂) := by
  intro p s
  simp only [tile2]
  split_ifs <;> cases p <;> simp_all

theorem noForkXm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoGuideForkXm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noForkXm_tile2 <;> intro p s <;> simp

theorem noForkXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) :
    NoGuideForkXm (readerTile p s b r) := by
  intro q st
  cases r <;> simp [readerTile, xm, xp, ym, yp, zm, zp] <;>
    split_ifs <;> simp_all

theorem noForkXm_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGuideForkXm (excursionTile p s b i) := by
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noForkXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoGuideForkXm x.2 := by
  obtain ⟨r,_,hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForkXm_readerTile p s b r

theorem noForkXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoGuideForkXm x.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForkXm_excursionTile p s b i

theorem noForkXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (startTile p s b) := by
  cases p <;> exact noForkXm_north_tile2 _ _ _ _

theorem noForkXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (startSecondTile p s b) := noForkXm_north_tile2 _ _ _ _

theorem noForkXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (bridgeStartTile p s b) := noForkXm_north_tile2 _ _ _ _

theorem noForkXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGuideForkXm (northCornerTile p s b) := noForkXm_north_tile2 _ _ _ _

theorem noForkXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGuideForkXm (northRunTile p s b i) := noForkXm_north_tile2 _ _ _ _

theorem noForkXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

theorem noForkXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

theorem noForkXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGuideForkXm x.2 := by
  cases p
  · simp [rawStorePiece,noForkXm_startTile,noForkXm_bridgeStartTile,
      noForkXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noForkXm_northRunTile false s b i
    · exact noForkXm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noForkXm_startTile,noForkXm_startSecondTile,
      noForkXm_bridgeStartTile,noForkXm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noForkXm_northRunTile true s b i
    · exact noForkXm_oddTerminal true s b (a,t) h

theorem noForkXm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideForkXm t) :
    NoGuideForkXm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

theorem noForkXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noForkXm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForkXm_north_tile2 _ _ _ _
    · simpa only [hbridge] using noForkXm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noForkXm_changedStoreTile p s b q t ht

theorem noForkXm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideForkXm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

theorem noForkXm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGuideForkXm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForkXm_returnTile p s b i q st

theorem noForkXm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoGuideForkXm t) :
    NoGuideForkXm (changedLoTile p s b q t) := by
  intro r st
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r st

theorem noForkXm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForkXm_north_tile2 _ _ _ _

theorem noForkXm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  exact noForkXm_north_tile2 _ _ _ _

theorem noForkXm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForkXm_changedReturnTile p s b i
    · exact noForkXm_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForkXm_changedReturnTile p s b i

theorem noForkXm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGuideForkXm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForkXm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoGuideForkXm t := by
      cases p
      · exact noForkXm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noForkXm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noForkXm_changedLoTile p s b q t ht

theorem noForkXm_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStationPiece p s b) :
    NoGuideForkXm x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noForkXm_readerPiece p s b x hreader
  · exact noForkXm_nativeStorePiece p s b x hstore
  · exact noForkXm_excursionPiece p s b x hexcursion
  · exact noForkXm_nativeReturnPiece p s b x hreturn

theorem incoming_ne_fork (i : Fin 63) :
    Tile.Construction.Passes.Fan.StructuralGuide.incoming i ≠ .fork := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.incoming
  split_ifs <;> simp

theorem outgoing_eq_fork_iff (i : Fin 63) :
    Tile.Construction.Passes.Fan.StructuralGuide.outgoing i = .fork ↔ i.val = 62 := by
  simp [Tile.Construction.Passes.Fan.StructuralGuide.outgoing]
  omega

theorem last_outgoing_direction :
    toward (thisPoint (62 : Fin 63)) (nextPoint (62 : Fin 63)) = xp := by decide

theorem noForkXm_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoGuideForkXm (guideTile p s i) := by
  intro q st hf
  simp only [guideTile] at hf
  split_ifs at hf
  · have h := (Label.guide.inj (Option.some.inj hf)).2.2
    exact incoming_ne_fork i h
  · have h := (Label.guide.inj (Option.some.inj hf)).2.2
    have hi : i.val = 62 := (outgoing_eq_fork_iff i).mp h
    have he : i = (62 : Fin 63) := Fin.ext hi
    subst i
    have hd : xm = xp := by
        simpa only [last_outgoing_direction] using ‹xm = toward (thisPoint (62 : Fin 63))
            (nextPoint (62 : Fin 63))›
    cases hd

theorem noForkXm_roleTile (p : Parity) (r :
    Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoGuideForkXm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.guide q st .fork)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.guide q st .fork)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.guide q st .fork)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) xm
  | head i =>
      simp only [roleTile,headTile]
      split_ifs
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | some bay => simp [hbay]
        | none =>
            simp only [hbay]
            exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
              (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
              (.guide q st .fork) (by simp) (by intro j; simp)
              (by intro d l h; cases h) xm
      · exact serialTile_ne_label (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun j => .route p (.headEdge j)) none i
          (.guide q st .fork) (by simp) (by intro j; simp)
          (by intro d l h; cases h) xm
  | tailFork => simp [roleTile,tailForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,xm,xp,ym,yp,zm,zp] <;> split_ifs <;> simp_all

theorem station_fork_receiver (p : Parity) (s : State)
    (u : State) (b : Bool) (hs : nextState u b = s)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.guide p s .fork)) :
    t = forkTile p u b := by
  obtain ⟨q,v,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact False.elim (noForkXm_nativeStationPiece q v c (x,t) hnative p s hf)
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hguide
      have he : guideTile q (nextState v c) j = t := congrArg Prod.snd hj
      rw [← he] at hf
      exact False.elim (noForkXm_guideTile q (nextState v c) j p s hf)
  · have he : t = forkTile q v c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf ⊢
    have hlabel : q = p ∧ nextState v c = s := by
      simpa [forkTile,xm,xp] using hf
    have hp : q = p := hlabel.1
    have hstate : nextState v c = s := hlabel.2
    subst q
    simp [forkTile,hs,hstate]

theorem station_fork_fibre (p : Parity) (u : State) (b : Bool) :
    stationFamily.fibre xm (some (.guide p (nextState u b) .fork)) = {forkTile p u b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_fork_receiver p (nextState u b) u b rfl t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,fork_guide_bond p u b⟩
    apply (mem_stationFamily_stock_iff _).mpr
    exact ⟨p,u,b,pos 31 1 0,by simp [stationPiece]⟩

theorem canonical_fork_fibre (p : Parity) (u : State) (b : Bool) :
    canonicalFanFamily.fibre xm (some (.guide p (nextState u b) .fork)) =
      {forkTile p u b} := by
  have hr : routeRoleFamily.fibre xm (some (.guide p (nextState u b) .fork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noForkXm_roleTile q r p (nextState u b) hf
  have hb : bfLauncherFamily.fibre xm (some (.guide p (nextState u b) .fork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hr,hb]
  simpa using station_fork_fibre p u b

/-- The final source guide point is immediately west of the fork; the fork
cell is absent from every preceding guide prefix. -/
theorem guide_fork_position :
    nbr (guidePos 62) xp = pos 31 1 0 ∧
    pos 31 1 0 ∉ guideOccupied 62 := by
  decide +revert

theorem guide_fork_parent :
    nbr (guidePos 62) xm ∈ guideOccupied 62 := by
  decide +revert

theorem last_incoming_direction :
    toward (thisPoint (62 : Fin 63)) (prevPoint (62 : Fin 63)) = xm := by decide

/-- The physical last guide tile has exactly the source fork tile as its
receiver. This transports the singleton fibre through positive glue physics. -/
theorem fork_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S
      (guideTile p (nextState u b) (62 : Fin 63)) xp ↔
      t = forkTile p u b := by
  have hf := canonical_fork_fibre p u b
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : guideTile p (nextState u b) (62 : Fin 63) xp =
      some (.guide p (nextState u b) .fork) := by
    simpa [last_outgoing_direction, Tile.Construction.Passes.Fan.StructuralGuide.outgoing] using
      guide_outgoing_face p (nextState u b) (62 : Fin 63)
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xm = some (.guide p (nextState u b) .fork) := by
      calc
        t xm = t xp.opposite := rfl
        _ = some g := hg
        _ = some (.guide p (nextState u b) .fork) := he.symm
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre xm
        (some (.guide p (nextState u b) .fork)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.guide p (nextState u b) .fork,hface,rfl,hpos _⟩

/-- The guide's final source row steps into the physical fork under the
actual occupied guide prefix. Its only other live face sees its predecessor. -/
theorem guide62_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (guideOccupied 62)
      ⟨guideMove p (nextState u b) 62, xp,
        (pos 31 1 0, forkTile p u b)⟩ := by
  refine ⟨guide_fork_position.1,guide_fork_position.2,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (fork_receiver_iff S hstock hpos p u b t).trans Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl guide_fork_parent
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [guideMove, guideIndex_eq 62 (by decide), guideTile,
        last_incoming_direction,last_outgoing_direction,hm,hd]

/-- Follow the actual source order through the 63 guide cells and then place
the shared decision fork. The final row consumes the source `.fork` port. -/
theorem guide_fork_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool)
    (n k : Nat) (hbound : k + n = 63) :
    RouteOK S (canonicalIndex S.tileSet) (guideOccupied k)
      (((List.range' k n).map (guideMove p (nextState u b))) ++
        [(pos 31 1 0, forkTile p u b)]) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.cons_append]
      cases n with
      | zero =>
          have hk : k = 62 := by omega
          subst k
          change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
            (guideOccupied 62)
            ⟨guideMove p (nextState u b) 62, out,
              (pos 31 1 0, forkTile p u b)⟩) ∧ True
          exact ⟨⟨xp,guide62_fork_localStep S hstock hpos p u b⟩,trivial⟩
      | succ n =>
          change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
            (guideOccupied k)
            ⟨guideMove p (nextState u b) k, out,
              guideMove p (nextState u b) (k+1)⟩) ∧ _
          constructor
          · have hk : k < 63 := by omega
            have hk1 : k+1 < 63 := by omega
            exact ⟨_,guide_source_localStep S hstock hpos p (nextState u b)
              ⟨u,b,rfl⟩ ⟨k,hk⟩ hk1⟩
          · have h := ih (k+1) (by omega)
            convert h using 1 <;>
              simp [guideOccupied_succ, guideMove, List.range'_succ,
                List.map_cons, List.cons_append]

/-- The guide plus its source fork is a complete local station route.
The fork appears once as the shared sentinel for the later exit branch. -/
theorem guide_fork_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (guidePiece p (nextState u b) ++
        [(pos 31 1 0, forkTile p u b)]) := by
  have h := guide_fork_range_route S hstock hpos p u b 63 0 (by omega)
  have heq : (List.range' 0 63).map (guideMove p (nextState u b)) =
      guidePiece p (nextState u b) := by
    apply List.ext_getElem
    · simp [guidePiece]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range']
      simp [guidePiece, guideMove, guidePos, guideIndex_eq i (by simpa using h₁)]
  simpa only [heq, guideOccupied, Finset.range_zero, Finset.image_empty,
    Finset.insert_empty] using h

end Tile.Construction.Passes.Fan.StationRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.StationRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralReader in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.StructuralReturn in
open Tile.Construction.Passes.Fan.StructuralGuide in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.Route in
open Tile.Construction.Passes.Fan.StructuralRouteRoles in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (u : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) {pos 7 1 0}
      (guidePiece p (nextState u b) ++
        [(pos 31 1 0, forkTile p u b)]) :=
  @Tile.Construction.Passes.Fan.StationRoute.guide_fork_route_proof
end
