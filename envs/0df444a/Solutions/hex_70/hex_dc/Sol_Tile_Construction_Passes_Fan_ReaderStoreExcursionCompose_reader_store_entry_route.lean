-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose.reader_store_entry_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:32:32.482386+00:00
-- url     : https://prove2.me/submissions/3ab83add-d755-429b-a284-6faeb422990f

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_34.hex_a4.Def_Tile_Construction_Passes_Fan_StoreNorthEntryReceivers
import Definitions.hex_74.hex_55.Def_Tile_Construction_Passes_Fan_StoreRoute
import Definitions.hex_19.hex_c2.Def_Tile_Construction_Passes_Fan_TerminalTailRoute
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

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

theorem reader_exit (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .branchLow xm = some (.north (.sa p s b)) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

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

-- source: Tile.Construction.Passes.Fan.ExcursionReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

theorem portCode_incoming (w : Output) (i : Fin (excursionPoints w).length) :
    portCode (excursionPoints w).length (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming,portCode,hi]
  · simp [incoming,portCode,hi]
    omega

theorem portCode_outgoing (w : Output) (i : Fin (excursionPoints w).length) :
    portCode (excursionPoints w).length (outgoing w i) = i.val + 1 := by
  by_cases hi : i.val + 1 < (excursionPoints w).length
  · simp [outgoing,portCode,hi]
  · simp [outgoing,portCode,hi]
    omega

theorem incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i (toward (excursionPoint (output s b) i)
      (predecessor (output s b) i)) = some (.excursion p s b (incoming i)) := by
  simp [excursionTile]

/-- Every excursion face preserves the full semantic transition key. -/
theorem receiver_label (q p : Parity) (u s : State) (c b : Bool)
    (j : Fin (excursionPoints (output u c)).length) (e : Direction 3) (g : ExcursionPort)
    (hf : excursionTile q u c j e = some (.excursion p s b g)) :
    q = p ∧ u = s ∧ c = b := by
  simp only [excursionTile] at hf
  split_ifs at hf
  · have h := Label.excursion.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have h := Label.excursion.inj (Option.some.inj hf)
    exact ⟨h.1,h.2.1,h.2.2.1⟩

end Tile.Construction.Passes.Fan.ExcursionReceivers



end

-- source: Tile.Construction.Passes.Fan.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralReader

/-- Each edge uses the advertised source port. -/
theorem source_face (p : Parity) (s : State) (b : Bool) (k : Edge) :
    readerTile p s b (source k) (out b k) = some (.north (port p s b k)) := by
  cases k <;> cases b <;> simp [readerTile, source, out, port, xp,xm,yp,ym,zp,zm]

/-- Reader receiver decoding is independent of how a physical reader type
was generated.  The three post-decision edges additionally recover its bit. -/
theorem receiver_unique (p q : Parity) (s u : State) (b c : Bool)
    (k : Edge) (r : Role)
    (h : readerTile q u c r (out b k).opposite = some (.north (port p s b k))) :
    readerTile q u c r = readerTile p s b (target k) := by
  cases k <;> cases r <;> cases b <;> cases c <;>
    simp_all [readerTile, port, out, target, xp,xm,yp,ym,zp,zm,Direction.opposite,
        AxisSign.opposite] <;> rfl

/-- The next reader tile receives the source port on the opposite face. -/
theorem target_face (p : Parity) (s : State) (b : Bool) (k : Edge) :
    readerTile p s b (target k) (out b k).opposite = some (.north (port p s b k)) := by
  cases k <;> cases b <;>
    simp [readerTile, target, out, port, xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite]

/-- The source coordinates match every selected internal reader edge. -/
theorem adjacent (b : Bool) (k : Edge) :
    nbr (readerPos b (source k)) (out b k) = readerPos b (target k) := by
  cases b <;> cases k <;> decide

end Tile.Construction.Passes.Fan.ReaderRoute



end

-- source: Tile.Construction.Passes.Fan.ExcursionEntranceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noExcEntrance_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit, g₁ ≠ .excursion q st bit .entrance)
        (h₂ : ∀ q st bit, g₂ ≠ .excursion q st bit .entrance) :
    NoExcEntrance (tile2 d₁ g₁ d₂ g₂) := by
  intro q st bit
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit (Option.some.inj h)
  · exact fun h => h₂ q st bit (Option.some.inj h)
  · simp

theorem noExcEntrance_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExcEntrance (readerTile p s b r) := by
  intro q st bit
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExcEntrance_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExcEntrance x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExcEntrance_readerTile p s b r

theorem noExcEntrance_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExcEntrance (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExcEntrance_tile2
  · intro q st bit; simp
  · intro q st bit; simp

theorem noExcEntrance_startTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (startTile p s b) := by
  cases p <;> exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (startSecondTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (bridgeStartTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (northCornerTile p s b) := by
  exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExcEntrance (northRunTile p s b i) := by
  exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExcEntrance x.2 := by
  cases p
  · simp [rawStorePiece, noExcEntrance_startTile, noExcEntrance_bridgeStartTile,
      noExcEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEntrance_northRunTile false s b i
    · exact noExcEntrance_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExcEntrance_startTile, noExcEntrance_startSecondTile,
      noExcEntrance_bridgeStartTile, noExcEntrance_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEntrance_northRunTile true s b i
    · exact noExcEntrance_oddTerminal true s b (a, t) h

theorem noExcEntrance_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEntrance (returnTile p s b i) := by
  intro q st bit
  simp only [returnTile]
  split_ifs <;> simp

theorem noExcEntrance_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEntrance t) :
    NoExcEntrance (changedStoreTile p s b q t) := by
  intro r st bit
  simp only [changedStoreTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact ht r st bit

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion entrance on its zp receiving face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExcEntrance_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExcEntrance t := noExcEntrance_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEntrance_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExcEntrance_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExcEntrance_changedStoreTile p s b q t ht

theorem noExcEntrance_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEntrance (changedReturnTile p s b i) := by
  intro q st bit
  simp only [changedReturnTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact noExcEntrance_returnTile p s b i q st bit

theorem noExcEntrance_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEntrance t) :
    NoExcEntrance (changedLoTile p s b q t) := by
  intro r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp_all [zp,zm,yp,ym,xp]
  exact ht r st bit

theorem noExcEntrance_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExcEntrance_north_tile2 _ _ _ _

theorem noExcEntrance_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExcEntrance_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the excursion entrance on its zp receiving face. -/
theorem noExcEntrance_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEntrance_changedReturnTile p s b i
    · exact noExcEntrance_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExcEntrance_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude excursion entrance on zp. -/
theorem noExcEntrance_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoExcEntrance x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noExcEntrance_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoExcEntrance t := by
      cases p
      · exact noExcEntrance_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noExcEntrance_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noExcEntrance_changedLoTile p s b q t ht

theorem noExcEntrance_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExcEntrance (forkTile p s b) := by
  intro q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExcEntrance (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExcEntrance (roleTile p r) := by
  intro q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .entrance)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) zp
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.excursion q st bit .entrance) (by simp)
        (by intro j; simp) (by intro d l h; cases h) zp
      cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
      | none => simpa [roleTile, headTile, hbay] using hbase
      | some bay => simp [roleTile, headTile, hbay]
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExcEntrance (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExcEntrance x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st bit
  simp only [guideTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.ExcursionEntranceExclusion



end

-- source: Tile.Construction.Passes.Fan.ReaderExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.ReaderRoute

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noReader_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, g₁ ≠ .north (port q st bit k))
    (h₂ : ∀ q st bit k, g₂ ≠ .north (port q st bit k)) :
    NoReader (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k (Option.some.inj h)
  · exact fun h => h₂ q st bit k (Option.some.inj h)
  · simp

theorem noReader_startTile (p : Parity) (s : State) (b : Bool) :
    NoReader (startTile p s b) := by
  cases p <;> apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoReader (startSecondTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoReader (bridgeStartTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoReader (northCornerTile p s b) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoReader (northRunTile p s b i) := by
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoReader x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoReader x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReader x.2 := by
  cases p
  · simp [rawStorePiece, noReader_startTile, noReader_bridgeStartTile,
      noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile false s b i
    · exact noReader_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noReader_startTile, noReader_startSecondTile,
      noReader_bridgeStartTile, noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile true s b i
    · exact noReader_oddTerminal true s b (a, t) h

theorem noReader_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoReader (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> cases k <;> simp [port]

theorem noReader_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReader t) :
    NoReader (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> first | exact ht e r st bit k | (cases k <;> simp [port])

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the reader internal-edge label on every face. This
feeds the station part of the joint reader receiver classification. -/
theorem noReader_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReader t := noReader_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]
    · simpa only [hbridge] using noReader_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReader_changedStoreTile p s b q t ht

theorem noReader_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoReader (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> first | exact noReader_returnTile p s b i e q st bit k | (cases k <;> simp [port])

theorem noReader_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReader t) :
    NoReader (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit k | (cases k <;> simp [port])

theorem noReader_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoReader x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

theorem noReader_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoReader x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the reader internal-edge label on every face. -/
theorem noReader_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noReader_changedReturnTile p s b i
    · apply noReader_tile2 <;> intro q st bit k <;> cases k <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noReader_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude reader internal-edge on every face. -/
theorem noReader_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noReader_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoReader t := by
      cases p
      · exact noReader_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noReader_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noReader_changedLoTile p s b q t ht

theorem noReader_forkTile (p : Parity) (s : State) (b : Bool) :
    NoReader (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases k <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noReader (p : Parity) (r : Role) :
    NoReader (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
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
              none i (.north (port q st bit k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Excursion labels form their own constructor namespace. -/
theorem excursion_noReader (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoReader x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

/-- Guide labels form their own constructor namespace. -/
theorem guide_noReader (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoReader x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.ReaderExclusion



end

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

-- source: Tile.Construction.Passes.Fan.ExcursionJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Construction.Passes.Fan.ExcursionExclusion

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The actual excursion roles are generated by their source station. -/
theorem excursion_mem_station (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  let a := excursionPoint (output s b) i
  refine ⟨p,s,b,pos a.1 a.2.1 a.2.2,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

end Tile.Construction.Passes.Fan.ExcursionJoint



end

-- source: Tile.Construction.Passes.Fan.ReaderJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ReaderRoute Tile.Construction.Passes.Fan.ReaderExclusion

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- A reader port in a station decodes its unique receiving reader tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Edge)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (out b k).opposite = some (.north (port p s b k))) :
    t = readerTile p s b (target k) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · obtain ⟨r,_,he⟩ := List.mem_map.mp hreader
            have ht := congrArg Prod.snd he
            change readerTile q u c r = t at ht
            rw [← ht] at hf ⊢
            exact receiver_unique p q s u b c k r hf
          · exact False.elim (noReader_nativeStorePiece q u c (x,t) hstore _ p s b k hf)
        · exact False.elim (excursion_noReader q u c (x,t) he _ p s b k hf)
      · exact False.elim (noReader_nativeReturnPiece q u c (x,t) hr _ p s b k hf)
    · exact False.elim (guide_noReader q (nextState u c) (x,t) hg _ p s b k hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noReader_forkTile q u c _ p s b k hf)

/-- All reader roles occur in their source station. -/
theorem reader_mem_station (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) :
    readerTile p s b r ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,readerPos b r,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨r,?_,rfl⟩
  cases r <;> simp

/-- The global station stock has exactly the selected reader receiver. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (k : Edge) :
    stationFamily.fibre (out b k).opposite (some (.north (port p s b k))) =
      {readerTile p s b (target k)} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b k t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨reader_mem_station p s b (target k),target_face p s b k⟩

/-- Shared launchers and release routes cannot receive reader-internal ports. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Edge) :
    canonicalFanFamily.fibre (out b k).opposite (some (.north (port p s b k))) =
      {readerTile p s b (target k)} := by
  let e := (out b k).opposite
  let g : Option Label := some (.north (port p s b k))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noReader q r e p s b k hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b k)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b k

/-- Every extra reader face is blank except its predecessor and the
unselected branch of the decision role. -/
theorem other_blank (p : Parity) (s : State) (b : Bool) (k : Edge)
    (e : Direction 3) (ho : e ≠ out b k) (hb : e ≠ back b k)
    (ha : k = .branch → e ≠ (if b then ym else yp)) :
    readerTile p s b (source k) e = none := by
  cases k <;> cases b <;>
    simp_all [readerTile, source, out, back]

/-- One reader step in the joint canonical stock.  Its incoming face and
only possible extra branch are blocked by explicit occupied neighbours. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Edge)
    (occupied : Finset (Position 3))
    (hfresh : readerPos b (target k) ∉ occupied)
    (hback : nbr (readerPos b (source k)) (back b k) ∈ occupied)
    (hguard : k = .branch →
      nbr (readerPos b (source k)) (if b then ym else yp) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b (source k),readerTile p s b (source k)), out b k,
        (readerPos b (target k),readerTile p s b (target k))⟩ := by
  refine ⟨adjacent b k,hfresh,?_,?_⟩
  · change indexedIncoming S (canonicalIndex S.tileSet)
      (readerTile p s b (source k)) (out b k) = {readerTile p s b (target k)}
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    rw [mem_incomingTiles,source_face]
    constructor
    · rintro ⟨ht,hbond⟩
      obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
      have hface : t (out b k).opposite = some (.north (port p s b k)) := by
        rw [hg,Option.some.inj he]
      have hm := Tile.Construction.Family.Family.mem_fibre.mpr
          ⟨by simpa only [hstock] using ht,hface⟩
      rw [canonical_fibre] at hm
      exact hm
    · intro ht
      have hm : t ∈ canonicalFanFamily.fibre (out b k).opposite
          (some (.north (port p s b k))) := by
        rw [canonical_fibre]
        exact ht
      obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
      refine ⟨by simpa only [hstock] using hs,?_⟩
      exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
        ⟨.north (port p s b k),hface,rfl,hpos _⟩
  · intro e he
    by_cases hb : e = back b k
    · subst e
      exact Or.inl hback
    · by_cases ha : k = .branch ∧ e = (if b then ym else yp)
      · exact Or.inl (ha.2.symm ▸ hguard ha.1)
      · right
        rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
        exact incomingTiles_of_blank (other_blank p s b k e he hb (by
          intro hk heq
          exact ha ⟨hk,heq⟩))

end Tile.Construction.Passes.Fan.ReaderJoint



end

-- source: Tile.Construction.Passes.Fan.ExcursionExit
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.ATAM

open Tile.Construction.Passes.Fan.ExcursionReceivers

/-- Convert a proved canonical fibre into the executable index query used
by LocalStepOK. Blank producer faces are deliberately outside this adapter. -/
theorem indexedIncoming_of_fibre (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (t target : PhysicalTile 3 Label) (d : Direction 3) (g : Label)
    (hface : t d = some g)
    (hfibre : canonicalFanFamily.fibre d.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) t d = {target} := by
  rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
  ext u
  rw [mem_incomingTiles,hface]
  constructor
  · rintro ⟨hu,hbond⟩
    obtain ⟨g',hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hf : u d.opposite = some g := by rw [hg,Option.some.inj he]
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using hu,hf⟩
    rw [hfibre] at hm
    exact hm
  · intro hu
    have hm : u ∈ canonicalFanFamily.fibre d.opposite (some g) := by
      rw [hfibre]; exact hu
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    exact ⟨by simpa only [hstock] using hs,
      (GluePhysics.bond_pos_iff S.glue _ _).mpr ⟨g,hf,rfl,hpos g⟩⟩

end Tile.Construction.Passes.Fan.ExcursionExit



end

-- source: Tile.Construction.Passes.Fan.StoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (.sa p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (.sa p s b)) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noSA_startSecond (p : Parity) (s : State) (b : Bool) :
    NoSA (startSecondTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

theorem noSA_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoSA (bridgeStartTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

theorem noSA_northCorner (p : Parity) (s : State) (b : Bool) :
    NoSA (northCornerTile p s b) := by
  apply noSA_tile2 <;> intro q u c <;> simp

theorem noSA_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoSA (northRunTile p s b i) := by
  apply noSA_tile2 <;> intro q u c <;> simp

theorem noSA_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoSA x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q u c <;> simp

theorem noSA_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoSA x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q u c <;> simp

/-- Only the initial source store row can carry an SA port. -/
theorem rawStore_sa_profile (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b,
      x = (pos 0 (sourceStartY b) 0,startTile p s b) ∨ NoSA x.2 := by
  cases p
  · intro x hx
    simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (noSA_bridgeStart false s b)
    · exact Or.inr (noSA_northCorner false s b)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (noSA_northRun false s b i)
    · exact Or.inr (noSA_evenTerminal false s b x hterm)
  · intro x hx
    simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (noSA_startSecond true s b)
    · exact Or.inr (noSA_bridgeStart true s b)
    · exact Or.inr (noSA_northCorner true s b)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (noSA_northRun true s b i)
    · exact Or.inr (noSA_oddTerminal true s b x hterm)

/-- The SA receiving face recovers the complete semantic reader key. -/
theorem start_receiver_label (p q : Parity) (s u : State) (b c : Bool)
    (hf : startTile q u c xp = some (.north (.sa p s b))) :
    q = p ∧ u = s ∧ c = b := by
  cases q <;> simpa [startTile,tile2,xp,xm,zp] using hf

/-- North17 bridges and the excursion patch introduce no SA port. -/
theorem noSA_changedStore (p : Parity) (s : State) (b : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (ht : NoSA t) :
    NoSA (changedStoreTile p s b a t) := by
  intro e q u c
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e q u c

/-- The entry row is outside every north17 and excursion patch site. -/
theorem changedStore_start (p : Parity) (s : State) (b : Bool) :
    changedStoreTile p s b (pos 0 (sourceStartY b) 0) (startTile p s b) = startTile p s b := by
  have hz : ∀ x y : Int, pos 0 (sourceStartY b) 0 ≠ pos x y 2 := by
    intro x y he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  have hx : ∀ y : Int, pos 0 (sourceStartY b) 0 ≠ pos 2 y 0 := by
    intro y he
    have h := congrFun he (0 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  funext e
  simp [changedStoreTile,hz,hx]

/-- Patching a raw source store cannot introduce another SA receiver. -/
theorem patched_rawStore_sa_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : changedStoreTile q u c x.1 x.2 xp = some (.north (.sa p s b))) :
    changedStoreTile q u c x.1 x.2 = startTile p s b := by
  rcases rawStore_sa_profile q u c x hx with he | hn
  · subst x
    rw [changedStore_start] at hf ⊢
    obtain ⟨hq,hu,hc⟩ := start_receiver_label p q s u b c hf
    subst q
    subst u
    subst c
    rfl
  · exact False.elim (noSA_changedStore q u c x.1 x.2 hn xp p s b hf)

/-- The inserted north17 bridge carries no SA port; all other native rows
inherit the raw source classification. -/
theorem nativeStore_sa_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 xp = some (.north (.sa p s b))) : x.2 = startTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · subst a
    simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have hn : NoSA (storeBridge q u c).2 := by
        apply noSA_tile2 <;> intro p s b <;> simp
      exact False.elim (hn xp p s b hf)
    · exact patched_rawStore_sa_receiver p q s u b c _ hraw hf
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    subst x
    exact patched_rawStore_sa_receiver p q s u b c (a,t) hraw hf

/-- The reader-side store entry is below the north17 insertion threshold. -/
theorem start_position (b w : Bool) :
    northShift (sourceStoreY w) (pos 0 (sourceStartY b) 0) = pos 0 (sourceStartY b) 0 := by
  cases b <;> cases w <;> decide

/-- The source entry receiver occurs at the original native store start. -/
theorem start_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos 0 (sourceStartY b) 0,startTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos 0 (sourceStartY b) 0,startTile p s b) ∈ rawStorePiece p s b := by
    cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos 0 (sourceStartY b) 0 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  simp [hz,start_position,changedStore_start]

end Tile.Construction.Passes.Fan.StoreReceivers



end

-- source: Tile.Construction.Passes.Fan.StoreEntryExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreEntryExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StoreReceivers

theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (.sa p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (.sa p s b)) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noSA_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoSA (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> simp

theorem noSA_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoSA (changedReturnTile p s b i) := by
  intro e q st bit
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noSA_returnTile p s b i e q st bit

theorem noSA_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoSA t) :
    NoSA (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit

theorem noSA_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoSA x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> intro q st bit <;> simp

theorem noSA_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoSA x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSA_tile2 <;> intro q st bit <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the store-entry SA port label on every face. -/
theorem noSA_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSA_changedReturnTile p s b i
    · apply noSA_tile2 <;> intro q st bit <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSA_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude store-entry SA port on every face. -/
theorem noSA_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSA_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoSA t := by
      cases p
      · exact noSA_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noSA_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noSA_changedLoTile p s b q t ht

theorem noSA_forkTile (p : Parity) (s : State) (b : Bool) :
    NoSA (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noSA (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoSA (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.sa q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.sa q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.sa q st bit))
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
              none i (.north (.sa q st bit)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.sa q st bit)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noSA (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoSA x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader SA is an outgoing xm port, never an xp receiving port. -/
theorem reader_noSA_xp (q p : Parity) (u s : State) (c b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece q u c) :
    x.2 xp ≠ some (.north (.sa p s b)) := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  cases r <;> cases c <;> simp [readerTile,xp,xm,yp,ym,zp,zm]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noSA (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoSA x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.StoreEntryExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreEntryJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreEntryJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreReceivers Tile.Construction.Passes.Fan.StoreEntryExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SA receiving face in a station identifies the native-store start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xp = some (.north (.sa p s b))) :
    t = startTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noSA_xp q p u s c b (x,t) hreader hf)
          · exact nativeStore_sa_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noSA q u c (x,t) he _ p s b hf)
      · exact False.elim (noSA_nativeReturnPiece q u c (x,t) hr _ p s b hf)
    · exact False.elim (guide_noSA q (nextState u c) (x,t) hg _ p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noSA_forkTile q u c _ p s b hf)

/-- The exact native-store start occurs in its source station. -/
theorem start_mem_station (p : Parity) (s : State) (b : Bool) :
    startTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos 0 (sourceStartY b) 0,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact start_mem_native p s b

/-- The station stock has exactly the source native-store entry receiver. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre xp (some (.north (.sa p s b))) =
      {startTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨start_mem_station p s b,by cases p <;> simp [startTile,tile2,xp,xm,zp]⟩

/-- Shared launchers and release routes cannot receive the store-entry SA port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre xp (some (.north (.sa p s b))) =
      {startTile p s b} := by
  let e := xp
  let g : Option Label := some (.north (.sa p s b))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noSA q r e p s b hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.sa p s b)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

end Tile.Construction.Passes.Fan.StoreEntryJoint



end

-- source: Tile.Construction.Passes.Fan.StoreEntryRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreEntryRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReaderRoute Tile.Construction.Passes.Fan.ReaderJoint

/-- The reader's final SA output faces the native-store start. Its only
other nonblank face meets the preceding reader tile. -/
theorem entry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos 0 (sourceStartY b) 0 ∉ occupied)
    (hback : readerPos b .branchBack ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(readerPos b .branchLow,readerTile p s b .branchLow),xm,
        (pos 0 (sourceStartY b) 0,startTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm = pos 0 (sourceStartY b) 0
    cases b <;> decide
  · exact Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xm (.north (.sa p s b)) (reader_exit p s b)
      (Tile.Construction.Passes.Fan.StoreEntryJoint.canonical_fibre p s b)
  · intro e he
    by_cases hb : e = (if b then ym else yp)
    · left
      subst e
      have heq : nbr (readerPos b .branchLow) (if b then ym else yp) =
          readerPos b .branchBack := by cases b <;> decide
      exact heq.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [readerTile,hb,he]

/-- The eight-reader source prefix routes through its native-store start
sentinel in the canonical FAN-local union. -/
theorem reader_store_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
        (readerPiece p s b ++ [(pos 0 (sourceStartY b) 0,startTile p s b)]) := by
  simp only [readerPiece,List.map_cons,List.map_nil,List.cons_append,List.nil_append,RouteOK]
  refine ⟨⟨out b .ln0, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln0
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .ln1, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .ln1
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .bi, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .bi
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .cp, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .cp
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .branch, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .branch
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .q, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .q
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨out b .d, ?_⟩, ?_⟩
  · apply localStep S hstock hpos p s b .d
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
  refine ⟨⟨xm, ?_⟩, trivial⟩
  apply entry_localStep S hstock hpos p s b
  · cases b <;> decide
  · cases b <;> decide

end Tile.Construction.Passes.Fan.StoreEntryRoute



end

-- source: Tile.Construction.Passes.Fan.StoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Full transition labels retain the source parity, state and read bit. -/
theorem transition_key (p q : Parity) (s u : State) (b c : Bool)
    (h : transition q u c = transition p s b) : q = p ∧ u = s ∧ c = b := by
  exact ⟨congrArg Transition.parity h,congrArg Transition.current h,
    congrArg Transition.readBit h⟩

theorem noStart_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr k, g₁ ≠ .north (.store tr k))
    (h₂ : ∀ tr k, g₂ ≠ .north (.store tr k)) :
    NoStart (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr k (Option.some.inj h)
  · exact fun h => h₂ tr k (Option.some.inj h)
  · simp

theorem noStart_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoStart (northRunTile p s b i) := by
  apply noStart_tile2 <;> intro tr k <;> simp

theorem noStart_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoStart x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noStart_tile2 <;> intro tr k <;> simp

theorem noStart_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoStart x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noStart_tile2 <;> intro tr k <;> simp

/-- Every store-start-labelled source move is one of the four initial rows. -/
theorem raw_profile (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece p s b) :
    x = (pos 0 (sourceStartY b) 0,startTile p s b) ∨
    x = receiver p s b .saSa2 ∨ x = receiver p s b .saSb ∨
    x = receiver p s b .sbSc ∨ NoStart x.2 := by
  cases p
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_run false s b i))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_evenTerminal false s b x hterm))))
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_run true s b i))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (noStart_oddTerminal true s b x hterm))))

/-- Matching a receiving port recovers the whole source move, including its
position. The outgoing faces cannot be mistaken for incoming faces. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool) (k : StoreEdge)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir k) = some (.north (.store (transition p s b) k))) :
    x = receiver p s b k := by
  rcases raw_profile q u c x hx with rfl | rfl | rfl | rfl | hn
  · cases q <;> cases k <;>
      simp [startTile,tile2,receiveDir,xp,xm,yp,ym,zp,zm] at hf
  · cases k <;> simp [receiver,startSecondTile,tile2,receiveDir,xp,xm,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · cases k <;> simp [receiver,bridgeStartTile,tile2,receiveDir,xp,xm,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · cases k <;> simp [receiver,northCornerTile,tile2,receiveDir,xp,xm,yp,ym,zp,zm] at hf
    obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf
    subst q; subst u; subst c
    rfl
  · exact False.elim (hn _ _ _ hf)

/-- All reader-side store prefix rows lie strictly below both north17
patch levels, independent of the encoded transition. -/
theorem changed_low (q : Parity) (u : State) (c b : Bool)
    (a : Position 3) (ha : a 1 = sourceStartY b) (t : PhysicalTile 3 Label) :
    changedStoreTile q u c a t = t := by
  have hy : sourceStartY b ≠ sourceStoreY (output u c).1 := by
    cases b <;> cases (output u c).1 <;> decide
  have hym : sourceStartY b ≠ sourceStoreY (output u c).1 - 1 := by
    cases b <;> cases (output u c).1 <;> decide
  have hn (x z : Int) : a ≠ pos x (sourceStoreY (output u c).1) z := by
    intro h
    have h' := congrFun h (1 : Fin 3)
    change a 1 = sourceStoreY (output u c).1 at h'
    exact hy (ha.symm.trans h')
  have hm : a ≠ pos (storeX q) (sourceStoreY (output u c).1 - 1) 2 := by
    intro h
    have h' := congrFun h (1 : Fin 3)
    change a 1 = sourceStoreY (output u c).1 - 1 at h'
    exact hym (ha.symm.trans h')
  funext e
  simp [changedStoreTile,hn,hm]

/-- The store-start labels cannot be introduced by a north17/excursion patch. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3)
    (tr : Transition) (k : StoreEdge)
    (hf : changedStoreTile q u c a t e = some (.north (.store tr k))) :
    t e = some (.north (.store tr k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The SA→SB upward port receives precisely the original bridge-start tile
in the north17-patched native store. -/
theorem native_lift_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 zm = some (.north (.store (transition p s b) .saSb))) :
    x.2 = bridgeStartTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = bridgeStartTile p s b := by
    subst x
    have hfraw := changed_face q u c a t zm (transition p s b) .saSb hf
    have he := raw_receiver p q s u b c .saSb (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (storeX p) (sourceStartY b) 1 at ha
    change t = bridgeStartTile p s b at ht
    subst a; subst t
    exact changed_low q u c b _ rfl _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,zm,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact bridge-start move survives north17 translation and patching. -/
theorem lift_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b) ∈
      rawStorePiece p s b := by cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (storeX p) (sourceStartY b) 1 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (1 : Int) = 2 at h
    omega
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b) 1) = pos (storeX p) (sourceStartY b) 1 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (storeX p) (sourceStartY b) 1) rfl]

end Tile.Construction.Passes.Fan.StoreStart



end

-- source: Tile.Construction.Passes.Fan.StoreStartExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreStartExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StoreStart

theorem noStart_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr k, g₁ ≠ .north (.store tr k))
    (h₂ : ∀ tr k, g₂ ≠ .north (.store tr k)) :
    NoStart (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr k (Option.some.inj h)
  · exact fun h => h₂ tr k (Option.some.inj h)
  · simp

theorem noStart_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoStart (returnTile p s b i) := by
  intro e tr k
  simp only [returnTile]
  split_ifs <;> simp

theorem noStart_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoStart (changedReturnTile p s b i) := by
  intro e tr k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noStart_returnTile p s b i e tr k

theorem noStart_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoStart t) :
    NoStart (changedLoTile p s b q t) := by
  intro e tr k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e tr k

theorem noStart_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoStart x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noStart_tile2 <;> intro tr k <;> simp

theorem noStart_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoStart x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noStart_tile2 <;> intro tr k <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the store-start port label on every face. -/
theorem noStart_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoStart x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noStart_changedReturnTile p s b i
    · apply noStart_tile2 <;> intro tr k <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noStart_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude store-start port on every face. -/
theorem noStart_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoStart x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noStart_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoStart t := by
      cases p
      · exact noStart_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noStart_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noStart_changedLoTile p s b q t ht

theorem noStart_forkTile (p : Parity) (s : State) (b : Bool) :
    NoStart (forkTile p s b) := by
  intro e tr k
  simp only [forkTile]
  split_ifs <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noStart (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoStart (roleTile p r) := by
  intro e tr k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.store tr k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.store tr k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.store tr k))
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
              none i (.north (.store tr k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.store tr k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noStart (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoStart x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels do not carry full-transition store-start ports. -/
theorem reader_noStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoStart x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  cases r <;> simp only [readerTile] <;> split_ifs <;> simp

/-- Excursion ports use their own label constructor. -/
theorem excursion_noStart (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoStart x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.StoreStartExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreOddEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreOddEntry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The odd SA→SA2 port identifies the second ground tile
in the north17-patched native store. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 xp = some (.north (.store (transition p s b) .saSa2))) :
    x.2 = startSecondTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = startSecondTile p s b := by
    subst x
    have hfraw := changed_face q u c a t xp (transition p s b) .saSa2 hf
    have he := raw_receiver p q s u b c .saSa2 (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (-1) (sourceStartY b) 0 at ha
    change t = startSecondTile p s b at ht
    subst a; subst t
    exact changed_low q u c b _ rfl _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,xp,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact odd second-start move survives north17 translation and patching. -/
theorem second_mem_native (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    (pos (-1) (sourceStartY b) 0,startSecondTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (-1) (sourceStartY b) 0,startSecondTile p s b) ∈
      rawStorePiece p s b := by subst p; simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (-1) (sourceStartY b) 0 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (0 : Int) = 2 at h
    omega
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (-1) (sourceStartY b) 0) = pos (-1) (sourceStartY b) 0 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (-1) (sourceStartY b) 0) rfl]

/-- The odd SA→SA2 receiving face identifies the native odd second-start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xp = some (.north (.store (transition p s b) .saSa2))) :
    t = startSecondTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .saSa2 hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .saSa2 hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .saSa2 hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .saSa2 hf)

/-- The exact odd second-start move occurs in its source station. -/
theorem second_mem_station (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    startSecondTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (-1) (sourceStartY b) 0,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact second_mem_native p s b hp

/-- The station stock has exactly the odd second-start receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    stationFamily.fibre xp (some (.north (.store (transition p s b) .saSa2))) =
      {startSecondTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨second_mem_station p s b hp,by simp [startSecondTile,tile2,zp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the odd SA→SA2 store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (hp : p = true) :
    canonicalFanFamily.fibre xp (some (.north (.store (transition p s b) .saSa2))) =
      {startSecondTile p s b} := by
  let e := xp
  let g : Option Label := some (.north (.store (transition p s b) .saSa2))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .saSa2 hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .saSa2)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b hp

/-- Odd store start moves west once before lifting. This source edge is
required by nativeStorePiece_route and the structural driver route field. -/
theorem oddEntry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (-1) (sourceStartY b) 0 ∉ occupied)
    (hback : nbr (pos 0 (sourceStartY b) 0) xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 0 (sourceStartY b) 0,startTile true s b),xm,
        (pos (-1) (sourceStartY b) 0,startSecondTile true s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos 0 (sourceStartY b) 0) xm = pos (-1) (sourceStartY b) 0
    cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xm (.north (.store (transition true s b) .saSa2))
    · simp [startTile,tile2,xp,xm,transitionOf]
    · exact canonical_fibre true s b rfl
  · intro e he
    by_cases hb : e = xp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [startTile,tile2,hb,he]

end Tile.Construction.Passes.Fan.StoreOddEntry



end

-- source: Tile.Construction.Passes.Fan.StoreLift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreLift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SA→SB receiving face identifies the native bridge-start tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.store (transition p s b) .saSb))) :
    t = bridgeStartTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_lift_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .saSb hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .saSb hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .saSb hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .saSb hf)

/-- The exact bridge-start move occurs in its source station. -/
theorem lift_mem_station (p : Parity) (s : State) (b : Bool) :
    bridgeStartTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (storeX p) (sourceStartY b) 1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact lift_mem_native p s b

/-- The station stock has exactly the bridge-start receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.north (.store (transition p s b) .saSb))) =
      {bridgeStartTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨lift_mem_station p s b,by simp [bridgeStartTile,tile2,zp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the SA→SB store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.north (.store (transition p s b) .saSb))) =
      {bridgeStartTile p s b} := by
  let e := zm
  let g : Option Label := some (.north (.store (transition p s b) .saSb))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .saSb hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .saSb)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

/-- One source store lift from the parity-selected ground tile to its
vertical bridge. This is consumed by the native-store route composition. -/
theorem storeLift_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (storeX p) (sourceStartY b) 1 ∉ occupied)
    (hback : nbr (pos (storeX p) (sourceStartY b) 0) xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 0,
          if p then startSecondTile p s b else startTile p s b),zp,
        (pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 0) zp =
      pos (storeX p) (sourceStartY b) 1
    cases p <;> cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zp (.north (.store (transition p s b) .saSb))
    · cases p <;> simp [startTile,startSecondTile,tile2,xp,xm,zp,transitionOf]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = xp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp [startTile,startSecondTile,tile2,hb,he]

end Tile.Construction.Passes.Fan.StoreLift



end

-- source: Tile.Construction.Passes.Fan.StoreCorner
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreCorner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart Tile.Construction.Passes.Fan.StoreStartExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The SB→SC upward port receives precisely the original north-corner tile
in the north17-patched native store. -/
theorem native_corner_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 zm = some (.north (.store (transition p s b) .sbSc))) :
    x.2 = northCornerTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = northCornerTile p s b := by
    subst x
    have hfraw := changed_face q u c a t zm (transition p s b) .sbSc hf
    have he := raw_receiver p q s u b c .sbSc (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change a = pos (storeX p) (sourceStartY b) 2 at ha
    change t = northCornerTile p s b at ht
    subst a; subst t
    exact changed_low q u c b _ rfl _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,zm,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact north-corner move survives north17 translation and patching. -/
theorem corner_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b) ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b) ∈
      rawStorePiece p s b := by cases p <;> simp [rawStorePiece]
  refine ⟨_,hmem,?_⟩
  have hz : pos (storeX p) (sourceStartY b) 2 ≠
      pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b = sourceStoreY (output s b).1 at h
    have hne : sourceStartY b ≠ sourceStoreY (output s b).1 := by
      cases (output s b).1 <;> cases b <;> decide
    exact hne h
  have hshift : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b) 2) = pos (storeX p) (sourceStartY b) 2 := by
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hz,hshift,changed_low p s b b (pos (storeX p) (sourceStartY b) 2) rfl]

/-- The SB→SC receiving face identifies the native north-corner tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.store (transition p s b) .sbSc))) :
    t = northCornerTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noStart q u c (x,t) hreader _ _ _ hf)
          · exact native_corner_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noStart q u c (x,t) he _ (transition p s b) .sbSc hf)
      · exact False.elim (noStart_nativeReturnPiece q u c (x,t) hr _ (transition p s b) .sbSc hf)
    · exact False.elim (guide_noStart q (nextState u c) (x,t) hg _ (transition p s b) .sbSc hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noStart_forkTile q u c _ (transition p s b) .sbSc hf)

/-- The exact north-corner move occurs in its source station. -/
theorem corner_mem_station (p : Parity) (s : State) (b : Bool) :
    northCornerTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,pos (storeX p) (sourceStartY b) 2,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact corner_mem_native p s b

/-- The station stock has exactly the north-corner receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.north (.store (transition p s b) .sbSc))) =
      {northCornerTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨corner_mem_station p s b,by simp [northCornerTile,tile2,yp,zm,transitionOf]⟩

/-- Shared launchers and release routes cannot receive the SB→SC store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.north (.store (transition p s b) .sbSc))) =
      {northCornerTile p s b} := by
  let e := zm
  let g : Option Label := some (.north (.store (transition p s b) .sbSc))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noStart q r e (transition p s b) .sbSc hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.store (transition p s b) .sbSc)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

/-- The SB→SC upward edge from bridge start to north corner. This bounded
step supplies an obligation for the future nativeStorePiece_route composition. -/
theorem storeCorner_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : pos (storeX p) (sourceStartY b) 2 ∉ occupied)
    (hback : nbr (pos (storeX p) (sourceStartY b) 1) zm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b),zp,
        (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 1) zp =
      pos (storeX p) (sourceStartY b) 2
    cases p <;> cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zp (.north (.store (transition p s b) .sbSc))
    · simp [bridgeStartTile,tile2,zm,zp,transitionOf]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = zm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [bridgeStartTile,tile2,hb,he]

end Tile.Construction.Passes.Fan.StoreCorner



end

-- source: Tile.Construction.Passes.Fan.StoreNorthEntryReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreNorthEntryReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

theorem even_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) 0)) := by
  intro hf
  have hn := count_pos c (output u c).1
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  omega

theorem odd_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) 0)) := by
  intro hf
  have hn := count_pos c (output u c).1
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  omega

theorem run_receiver (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (northRunCount c (output u c).1))
    (hf : northRunTile q u c i ym = some (.north (.northPath (transition p s b) 0))) :
    (pos (storeX q) (sourceStartY c + 1 + (i.val : Int)) 2,northRunTile q u c i) =
      firstMove p s b := by
  have ht : transition q u c = transition p s b ∧ i.val = 0 := by
    simpa [northRunTile,transitionOf,tile2,ym,yp] using hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c ht.1
  subst q; subst u; subst c
  have hi : i = firstIndex s b := Fin.ext ht.2
  subst i
  simp [firstMove,firstIndex]

/-- The corner's northPath-0 output has exactly source run row zero as
its raw store receiver. The terminal label uses the positive run length. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) 0))) :
    x = firstMove p s b := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p false s u b c i hf
    · exact False.elim (even_terminal_excludes p false s u b c x hterm hf)
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,xm] at hf
    · simp [startSecondTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p true s u b c i hf
    · exact False.elim (odd_terminal_excludes p true s u b c x hterm hf)

/-- The first run row has y=0 or4, below both north17 patch levels. -/
theorem changed_first (q p : Parity) (u s : State) (c b : Bool)
    (t : PhysicalTile 3 Label) :
    changedStoreTile q u c (firstMove p s b).1 t = t := by
  have hn (x z : Int) : (firstMove p s b).1 ≠
      pos x (sourceStoreY (output u c).1) z := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output u c).1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output u c).1 := by
      cases (output u c).1 <;> cases b <;> decide
    exact hne h
  have hm : (firstMove p s b).1 ≠
      pos (storeX q) (sourceStoreY (output u c).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output u c).1 - 1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output u c).1 - 1 := by
      cases (output u c).1 <;> cases b <;> decide
    exact hne h
  funext e
  simp [changedStoreTile,hn,hm]

/-- Native store patches never introduce a northPath port. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3) (tr : Transition)
    (hf : changedStoreTile q u c a t e = some (.north (.northPath tr 0))) :
    t e = some (.north (.northPath tr 0)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The first north-run receiver is unchanged by the native-store patches. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) 0))) :
    x.2 = (firstMove p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (firstMove p s b).2 := by
    subst x
    have hfraw := changed_face q u c a t ym (transition p s b) hf
    have he := raw_receiver p q s u b c (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    exact changed_first q p u s c b _
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The exact first run move belongs to the native store at its source position. -/
theorem first_mem_native (p : Parity) (s : State) (b : Bool) :
    firstMove p s b ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : firstMove p s b ∈ rawStorePiece p s b := by
    have hr : firstMove p s b ∈ (List.finRange (northRunCount b (output s b).1)).map
        (fun i => (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
                    northRunTile p s b i)) := by
      apply List.mem_map.mpr
      refine ⟨firstIndex s b,by simp,?_⟩
      simp [firstMove,firstIndex]
    cases p <;> simp only [rawStorePiece,List.mem_append] <;> aesop
  refine ⟨_,hmem,?_⟩
  have hn : (firstMove p s b).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (output s b).1 at h
    have hne : sourceStartY b + 1 ≠ sourceStoreY (output s b).1 := by
      cases (output s b).1 <;> cases b <;> decide
    exact hne h
  have hshift : northShift (sourceStoreY (output s b).1) (firstMove p s b).1 =
      (firstMove p s b).1 := by
    change northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStartY b + 1) 2) = pos (storeX p) (sourceStartY b + 1) 2
    cases (output s b).1 <;> cases p <;> cases b <;> decide
  simp [hn,hshift,changed_first p p s s b b]

end Tile.Construction.Passes.Fan.StoreNorthEntryReceivers



end

-- source: Tile.Construction.Passes.Fan.StoreNorthEntryExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreNorthEntryExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StoreStart

theorem noNorth_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr k, g₁ ≠ .north (.northPath tr k))
    (h₂ : ∀ tr k, g₂ ≠ .north (.northPath tr k)) :
    NoNorth (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr k (Option.some.inj h)
  · exact fun h => h₂ tr k (Option.some.inj h)
  · simp

theorem noNorth_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoNorth (returnTile p s b i) := by
  intro e tr k
  simp only [returnTile]
  split_ifs <;> simp

theorem noNorth_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoNorth (changedReturnTile p s b i) := by
  intro e tr k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noNorth_returnTile p s b i e tr k

theorem noNorth_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoNorth t) :
    NoNorth (changedLoTile p s b q t) := by
  intro e tr k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e tr k

theorem noNorth_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoNorth x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noNorth_tile2 <;> intro tr k <;> simp

theorem noNorth_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoNorth x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noNorth_tile2 <;> intro tr k <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the north-run port label on every face. -/
theorem noNorth_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoNorth x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noNorth_changedReturnTile p s b i
    · apply noNorth_tile2 <;> intro tr k <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noNorth_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude north-run port on every face. -/
theorem noNorth_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoNorth x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noNorth_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoNorth t := by
      cases p
      · exact noNorth_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noNorth_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noNorth_changedLoTile p s b q t ht

theorem noNorth_forkTile (p : Parity) (s : State) (b : Bool) :
    NoNorth (forkTile p s b) := by
  intro e tr k
  simp only [forkTile]
  split_ifs <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noNorth (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoNorth (roleTile p r) := by
  intro e tr k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.northPath tr k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.northPath tr k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.northPath tr k))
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
              none i (.north (.northPath tr k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.northPath tr k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noNorth (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoNorth x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels do not carry full-transition north-run ports. -/
theorem reader_noNorth (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoNorth x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  cases r <;> simp only [readerTile] <;> split_ifs <;> simp

/-- Excursion ports use their own label constructor. -/
theorem excursion_noNorth (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoNorth x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr k
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.StoreNorthEntryExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreNorthEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreNorthEntry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreNorthEntryReceivers

open Tile.Construction.Passes.Fan.StoreNorthEntryExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The northPath-0 receiving face identifies the native first north-run tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.northPath (transition p s b) 0))) :
    t = (firstMove p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noNorth q u c (x,t) hreader _ _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noNorth q u c (x,t) he _ (transition p s b) 0 hf)
      · exact False.elim (noNorth_nativeReturnPiece q u c (x,t) hr _ (transition p s b) 0 hf)
    · exact False.elim (guide_noNorth q (nextState u c) (x,t) hg _ (transition p s b) 0 hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noNorth_forkTile q u c _ (transition p s b) 0 hf)

/-- The exact first north-run move occurs in its source station. -/
theorem first_mem_station (p : Parity) (s : State) (b : Bool) :
    (firstMove p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(firstMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact first_mem_native p s b

/-- The station stock has exactly the first north-run receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre ym (some (.north (.northPath (transition p s b) 0))) =
      {(firstMove p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨first_mem_station p s b,by simp [firstMove,northRunTile,firstIndex,tile2,ym,yp,
        transitionOf]⟩

/-- Shared launchers and release routes cannot receive the northPath-0 store port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.northPath (transition p s b) 0))) =
      {(firstMove p s b).2} := by
  let e := ym
  let g : Option Label := some (.north (.northPath (transition p s b) 0))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noNorth q r e (transition p s b) 0 hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.northPath (transition p s b) 0)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

/-- The first northbound step, from the corner to run index zero. The
terminal cannot alias this receiver because its northPath index is positive.
This is one obligation for the future nativeStorePiece_route composition. -/
theorem northEntry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (firstMove p s b).1 ∉ occupied)
    (hback : nbr (pos (storeX p) (sourceStartY b) 2) zm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos (storeX p) (sourceStartY b) 2,northCornerTile p s b),yp,
        firstMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (pos (storeX p) (sourceStartY b) 2) yp =
      pos (storeX p) (sourceStartY b + 1) 2
    cases p <;> cases b <;> decide
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.northPath (transition p s b) 0))
    · simp [northCornerTile,tile2,yp,zm,transitionOf]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = zm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [northCornerTile,tile2,hb,he]

end Tile.Construction.Passes.Fan.StoreNorthEntry



end

-- source: Tile.Construction.Passes.Fan.NorthRunReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

/-- The source run length ends exactly one row below the terminal. -/
theorem run_end (b w : Bool) :
    sourceStartY b + 1 + (northRunCount b w : Int) = sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- Every run index is below the native insertion threshold. -/
theorem run_below (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (runPos p b i.val) 1 < sourceStoreY (output s b).1 := by
  change sourceStartY b + 1 + (i.val : Int) < sourceStoreY (output s b).1
  have hi : (i.val : Int) < (northRunCount b (output s b).1 : Int) := by exact_mod_cast i.isLt
  have he := run_end b (output s b).1
  omega

/-- North17 shifts no run-row position. -/
theorem shift_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    northShift (sourceStoreY (output s b).1) (runPos p b i.val) = runPos p b i.val := by
  have hn := not_le.mpr (run_below p s b i)
  change pos (storeX p)
    (sourceStartY b + 1 + (i.val : Int) +
      if sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) then 1 else 0) 2 = _
  change ¬sourceStoreY (output s b).1 ≤ sourceStartY b + 1 + (i.val : Int) at hn
  simp [hn,runPos]

theorem even_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) k)) := by
  intro hf
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf.1
  subst q; subst u; subst c
  omega

theorem odd_terminal_excludes (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal q u c) :
    x.2 ym ≠ some (.north (.northPath (transition p s b) k)) := by
  intro hf
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tile2,ym,yp,xp,xm,zp,zm] at hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c hf.1
  subst q; subst u; subst c
  omega

theorem run_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (i : Fin (northRunCount c (output u c).1))
    (hf : northRunTile q u c i ym = some (.north (.northPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b ∧ rawRunMove q u c i = rawRunMove p s b ⟨k,hk⟩ := by
  have ht : transition q u c = transition p s b ∧ i.val = k := by
    simpa [northRunTile,transitionOf,tile2,ym,yp] using hf
  obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c ht.1
  subst q; subst u; subst c
  have hi : i = ⟨k,hk⟩ := Fin.ext ht.2
  subst i
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A receiving run label below the terminal index determines all semantic
parameters and the exact raw source move. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b ∧ x = rawRunMove p s b ⟨k,hk⟩ := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p false s u b c k hk i hf
    · exact False.elim (even_terminal_excludes p false s u b c k hk x hterm hf)
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hrun) | hterm
    · simp [startTile,tile2,ym,xp,xm] at hf
    · simp [startSecondTile,tile2,ym,xp,zp] at hf
    · simp [bridgeStartTile,tile2,ym,zm,zp] at hf
    · simp [northCornerTile,tile2,ym,zm,yp] at hf
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrun
      exact run_receiver p true s u b c k hk i hf
    · exact False.elim (odd_terminal_excludes p true s u b c k hk x hterm hf)

/-- Native patches never introduce northPath labels. -/
theorem changed_face (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (e : Direction 3) (tr : Transition) (k : Nat)
    (hf : changedStoreTile q u c a t e = some (.north (.northPath tr k))) :
    t e = some (.north (.northPath tr k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> simp_all

/-- The actual native receiver includes its outgoing bridge patch when the
queried row is the last run row. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < northRunCount b (output s b).1)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.northPath (transition p s b) k))) :
    x.2 = (nativeRunMove p s b ⟨k,hk⟩).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nativeRunMove p s b ⟨k,hk⟩).2 := by
    subst x
    have hfraw := changed_face q u c a t ym (transition p s b) k hf
    obtain ⟨hq,hu,hc,he⟩ := raw_receiver p q s u b c k hk (a,t) hraw hfraw
    subst q; subst u; subst c
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    rfl
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- Every native run row occurs at its source position in nativeStorePiece. -/
theorem native_mem (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    nativeRunMove p s b i ∈ nativeStorePiece p s b := by
  apply List.mem_flatMap.mpr
  have hmem : rawRunMove p s b i ∈ rawStorePiece p s b := by
    have hr : rawRunMove p s b i ∈ (List.finRange (northRunCount b (output s b).1)).map
        (fun j => (runPos p b j.val,northRunTile p s b j)) := by
      exact List.mem_map.mpr ⟨i,by simp,rfl⟩
    cases p <;> simp only [rawStorePiece,List.mem_append] <;> aesop
  refine ⟨_,hmem,?_⟩
  have hn : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hn
  simp [hn,nativeRunMove,rawRunMove,shift_run]

/-- The native patch never changes the incoming ym face of a run row. -/
theorem native_incoming (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (nativeRunMove p s b i).2 ym = some (.north (.northPath (transition p s b) i.val)) := by
  have hn : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hn
  simp [nativeRunMove,changedStoreTile,hn,northRunTile,tile2,ym,yp,xp,zm,rawRunMove,transitionOf]

end Tile.Construction.Passes.Fan.NorthRunReceivers



end

-- source: Tile.Construction.Passes.Fan.NorthRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NorthRun

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.Construction.Passes.Fan.StoreNorthEntryExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The northPath-0 receiving face identifies the native north-run tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.northPath (transition p s b) i.val))) :
    t = (nativeRunMove p s b i).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noNorth q u c (x,t) hreader _ _ _ hf)
          · exact native_receiver p q s u b c i.val i.isLt (x,t) hstore hf
        · exact False.elim (excursion_noNorth q u c (x,t) he _ (transition p s b) i.val hf)
      · exact False.elim (noNorth_nativeReturnPiece q u c (x,t) hr _ (transition p s b) i.val hf)
    · exact False.elim (guide_noNorth q (nextState u c) (x,t) hg _ (transition p s b) i.val hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noNorth_forkTile q u c _ (transition p s b) i.val hf)

/-- The exact native north-run move occurs in its source station. -/
theorem native_mem_station (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    (nativeRunMove p s b i).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nativeRunMove p s b i).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact native_mem p s b i

/-- The station stock has exactly the native north-run receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    stationFamily.fibre ym (some (.north (.northPath (transition p s b) i.val))) =
      {(nativeRunMove p s b i).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b i t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨native_mem_station p s b i,native_incoming p s b i⟩

/-- Shared launchers and release routes cannot receive the source northPath port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    canonicalFanFamily.fibre ym (some (.north (.northPath (transition p s b) i.val))) =
      {(nativeRunMove p s b i).2} := by
  let e := ym
  let g : Option Label := some (.north (.northPath (transition p s b) i.val))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noNorth q r e (transition p s b) i.val hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.northPath (transition p s b) i.val)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b i

/-- Consecutive source north-run rows are adjacent in yp. -/
theorem run_next (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) yp = runPos p b (i+1) := by
  funext a
  fin_cases a <;>
    simp [runPos,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,pos] <;> omega

/-- Every source run row with a successor precedes the last-row patch. -/
theorem interior_unpatched (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1) :
    (nativeRunMove p s b i).2 = northRunTile p s b i := by
  have hn (x z : Int) : runPos p b i.val ≠ pos x (sourceStoreY (output s b).1) z := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have hb := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  have hm : runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + (i.val : Int) = sourceStoreY (output s b).1 - 1 at h
    have hend := run_end b (output s b).1
    have hib : (i.val : Int) + 1 < (northRunCount b (output s b).1 : Int) := by exact_mod_cast hi
    omega
  funext e
  simp [nativeRunMove,rawRunMove,changedStoreTile,hn,hm]

/-- One ordinary northPath edge, including its patched last-row receiver.
The last run row's outgoing bridge edge is deliberately outside i+1<n. -/
theorem interior_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1)
    (occupied : Finset (Position 3))
    (hfresh : runPos p b (i.val+1) ∉ occupied)
    (hback : nbr (runPos p b i.val) ym ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨nativeRunMove p s b i,yp,nativeRunMove p s b ⟨i.val+1,hi⟩⟩ := by
  refine ⟨run_next p b i.val,hfresh,?_,?_⟩
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.northPath (transition p s b) (i.val+1)))
    · rw [interior_unpatched p s b i hi]
      simp [northRunTile,tile2,yp,ym,transitionOf]
    · exact canonical_fibre p s b ⟨i.val+1,hi⟩
  · intro e he
    by_cases hb : e = ym
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      change (nativeRunMove p s b i).2 e = none
      rw [interior_unpatched p s b i hi]
      simp [northRunTile,tile2,hb,he]

end Tile.Construction.Passes.Fan.NorthRun



end

-- source: Tile.Construction.Passes.Fan.NorthRunRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NorthRunRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.NorthRunReceivers Tile.Construction.Passes.Fan.NorthRun

/-- Strictly increasing source y coordinates give successor vacancy. -/
theorem next_vacant (p : Parity) (b : Bool) (i : Nat) :
    runPos p b (i+1) ∉ occupied p b i := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + ((i+1 : Nat) : Int) = sourceStartY b at h
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_range.mp hj
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + (j : Int) = sourceStartY b + 1 + ((i+1 : Nat) : Int) at h
    omega

/-- The previous row, or the north corner at index zero, blocks the ym face. -/
theorem previous_occupied (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) ym ∈ occupied p b i := by
  by_cases hz : i = 0
  · subst i
    have he : nbr (runPos p b 0) ym = pos (storeX p) (sourceStartY b) 2 := by
      cases p <;> cases b <;> decide
    simp [he,occupied]
  · have hnext := run_next p b (i-1)
    have he : i-1+1 = i := by omega
    rw [he] at hnext
    have hprev : nbr (runPos p b i) ym = runPos p b (i-1) := by
      rw [←hnext]
      exact nbr_nbr_opposite _ yp
    rw [hprev]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i-1,by simp only [Finset.mem_range]; omega,rfl⟩

/-- Advancing one row inserts exactly its source position. -/
theorem occupied_succ (p : Parity) (b : Bool) (i : Nat) :
    occupied p b (i+1) = insert (runPos p b i) (occupied p b i) := by
  have hr : Finset.range (i+1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

/-- Source y ordering supplies both geometric premises of each interior step. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p b i.val)
      ⟨move p s b i.val,yp,move p s b (i.val+1)⟩ := by
  exact interior_localStep S hstock hpos p s b i hi (occupied p b i.val)
    (next_vacant p b i.val) (previous_occupied p b i.val)

end Tile.Construction.Passes.Fan.NorthRunRoute



end

-- source: Tile.Construction.Passes.Fan.StoreBridgeReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreBridgeReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

open Tile.Construction.Passes.Fan.NorthRunReceivers

theorem noBridgeZero_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 false))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 false)) :
    NoBridgeZero (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

theorem noBridgeZero_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (startTile p s b) := by
  cases p <;> apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (startSecondTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (bridgeStartTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (northCornerTile p s b) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeZero (northRunTile p s b i) := by
  apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeZero x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeZero_startTile, noBridgeZero_bridgeStartTile,
      noBridgeZero_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeZero_northRunTile false s b i
    · exact noBridgeZero_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeZero_startTile, noBridgeZero_startSecondTile,
      noBridgeZero_bridgeStartTile, noBridgeZero_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeZero_northRunTile true s b i
    · exact noBridgeZero_oddTerminal true s b (a, t) h

/-- The raw source contains no bridge-zero labels. Native patches on ym
either install bridge 0 true or preserve that raw face, never bridge 0 false. -/
theorem changed_no_bridge_ym (q : Parity) (u : State) (c : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label) (ht : NoBridgeZero t) (tr : Transition) :
    changedStoreTile q u c a t ym ≠ some (.north (.bridge tr 0 false)) := by
  intro hf
  simp [changedStoreTile,ym,yp,xp,zm] at hf
  split_ifs at hf
  · simp at hf
  · exact ht ym tr hf

/-- The inserted store bridge is the sole native-store receiving tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.bridge (transition p s b) 0 false))) :
    x.2 = (storeBridge p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noBridgeZero_rawStorePiece q u c (a,t) hraw
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · subst a
    simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · have he : transition q u c = transition p s b := by
        simpa [storeBridge,tile2,ym,yp] using hf
      obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c he
      subst q; subst u; subst c
      rfl
    · exact False.elim (changed_no_bridge_ym q u c _ t ht _ hf)
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    subst x
    exact False.elim (changed_no_bridge_ym q u c a t ht _ hf)

/-- The first raw terminal row triggers insertion of the store bridge. -/
theorem bridge_mem_native (p : Parity) (s : State) (b : Bool) :
    storeBridge p s b ∈ nativeStorePiece p s b := by
  have hraw : ∃ t, (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ∈ rawStorePiece p s b := by
    cases p
    · refine ⟨tile2 ym (.north (.northPath (transition false s b) (northRunCount b (output s b).1)))
        xp (.north (.evenJog (transition false s b) 0)),?_⟩
      simp [rawStorePiece,evenTerminal,transitionOf,storeX]
    · refine ⟨tile2 ym (.north (.northPath (transition true s b) (northRunCount b (output s b).1)))
        zm (.north (.oddRepair (transition true s b) 0)),?_⟩
      simp [rawStorePiece,oddTerminal,transitionOf,storeX]
  obtain ⟨t,ht⟩ := hraw
  apply List.mem_flatMap.mpr
  exact ⟨_,ht,by simp⟩

/-- The final run row is at Y−1. -/
theorem last_position (p : Parity) (s : State) (b : Bool) :
    (nativeRunMove p s b (lastIndex s b)).1 = pos (storeX p) (sourceStoreY (output s b).1 - 1)
        2 := by
  have hn := count_two b (output s b).1
  have hend := run_end b (output s b).1
  funext a
  fin_cases a <;> simp [nativeRunMove,rawRunMove,runPos,lastIndex,pos] <;> omega

/-- Exact faces of the final native run row, including its bridge output. -/
theorem last_tile (p : Parity) (s : State) (b : Bool) :
    (nativeRunMove p s b (lastIndex s b)).2 =
      tile2 ym (.north (.northPath (transition p s b) (northRunCount b (output s b).1 - 1)))
        yp (.north (.bridge (transition p s b) 0 false)) := by
  have hp : (rawRunMove p s b (lastIndex s b)).1 =
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := last_position p s b
  have hn (x z : Int) : (rawRunMove p s b (lastIndex s b)).1 ≠
      pos x (sourceStoreY (output s b).1) z := by
    intro he
    have h := congrFun (hp.symm.trans he) (1 : Fin 3)
    change sourceStoreY (output s b).1 - 1 = sourceStoreY (output s b).1 at h
    omega
  change ∀ (x z : Int), runPos p b (northRunCount b (output s b).1 - 1) ≠
    pos x (sourceStoreY (output s b).1) z at hn
  funext e
  by_cases he : e = yp
  · subst e
    simp [nativeRunMove,changedStoreTile,hp,tile2,yp,ym]
  · simp [nativeRunMove,changedStoreTile,hn,he,rawRunMove,northRunTile,tile2,transitionOf,lastIndex]

/-- The incoming neighbour at the bridge cut is the preceding run row at Y−2. -/
theorem last_predecessor (p : Parity) (s : State) (b : Bool) :
    nbr (nativeRunMove p s b (lastIndex s b)).1 ym =
      pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 := by
  rw [last_position]
  funext a
  fin_cases a <;>
    simp [nbr,Position.translate,Direction.step,AxisSign.coefficient,ym,pos] <;> omega

end Tile.Construction.Passes.Fan.StoreBridgeReceivers



end

-- source: Tile.Construction.Passes.Fan.StoreBridgeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreBridgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StoreBridgeReceivers

theorem noBridgeZero_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 false))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 false)) :
    NoBridgeZero (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

theorem noBridgeZero_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeZero (returnTile p s b i) := by
  intro e tr
  simp only [returnTile]
  split_ifs <;> simp

theorem noBridgeZero_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeZero (changedReturnTile p s b i) := by
  intro e tr
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noBridgeZero_returnTile p s b i e tr

theorem noBridgeZero_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeZero t) :
    NoBridgeZero (changedLoTile p s b q t) := by
  intro e tr
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e tr

theorem noBridgeZero_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noBridgeZero_tile2 <;> intro tr <;> simp

theorem noBridgeZero_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noBridgeZero_tile2 <;> intro tr <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the bridge-zero incoming port label on every face. -/
theorem noBridgeZero_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noBridgeZero_changedReturnTile p s b i
    · apply noBridgeZero_tile2 <;> intro tr <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noBridgeZero_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude bridge-zero incoming port on every face. -/
theorem noBridgeZero_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoBridgeZero x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noBridgeZero_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoBridgeZero t := by
      cases p
      · exact noBridgeZero_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noBridgeZero_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noBridgeZero_changedLoTile p s b q t ht

theorem noBridgeZero_forkTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeZero (forkTile p s b) := by
  intro e tr
  simp only [forkTile]
  split_ifs <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noBridgeZero (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoBridgeZero (roleTile p r) := by
  intro e tr
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.bridge tr 0 false))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 false))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 false))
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
              none i (.north (.bridge tr 0 false)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.bridge tr 0 false)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noBridgeZero (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoBridgeZero x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels do not carry full-transition bridge-zero incoming port. -/
theorem reader_noBridgeZero (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoBridgeZero x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  cases r <;> simp only [readerTile] <;> split_ifs <;> simp

/-- Excursion ports use their own label constructor. -/
theorem excursion_noBridgeZero (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoBridgeZero x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.StoreBridgeExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreBridge

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreBridgeReceivers

open Tile.Construction.Passes.Fan.StoreBridgeExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The incoming bridge-zero face identifies the native store-bridge tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.bridge (transition p s b) 0 false))) :
    t = (storeBridge p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noBridgeZero q u c (x,t) hreader _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noBridgeZero q u c (x,t) he _ (transition p s b) hf)
      · exact False.elim (noBridgeZero_nativeReturnPiece q u c (x,t) hr _ (transition p s b) hf)
    · exact False.elim (guide_noBridgeZero q (nextState u c) (x,t) hg _ (transition p s b) hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noBridgeZero_forkTile q u c _ (transition p s b) hf)

/-- The exact store-bridge move occurs in its source station. -/
theorem bridge_mem_station (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(storeBridge p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact bridge_mem_native p s b

/-- The station stock has exactly the store-bridge receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre ym (some (.north (.bridge (transition p s b) 0 false))) =
      {(storeBridge p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨bridge_mem_station p s b,by simp [storeBridge,tile2,ym,yp]⟩

/-- Shared launchers and release routes cannot receive the incoming bridge-zero port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition p s b) 0 false))) =
      {(storeBridge p s b).2} := by
  let e := ym
  let g : Option Label := some (.north (.bridge (transition p s b) 0 false))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeZero q r e (transition p s b) hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.bridge (transition p s b) 0 false)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

open Tile.Construction.Passes.Fan.NorthRunReceivers

/-- The patched final run row leads to the inserted store bridge. The next
bridge-to-terminal edge is outside this theorem. -/
theorem bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (storeBridge p s b).1 ∉ occupied)
    (hback : pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨nativeRunMove p s b (lastIndex s b),yp,storeBridge p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · change nbr (nativeRunMove p s b (lastIndex s b)).1 yp = (storeBridge p s b).1
    rw [last_position]
    funext a
    fin_cases a <;>
      simp [storeBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.bridge (transition p s b) 0 false))
    · rw [last_tile]
      simp [tile2,yp,ym]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = ym
    · subst e
      left
      change nbr (nativeRunMove p s b (lastIndex s b)).1 ym ∈ occupied
      simpa only [last_predecessor] using hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      change (nativeRunMove p s b (lastIndex s b)).2 e = none
      rw [last_tile]
      simp [tile2,hb,he]

/-- The bridge lies beyond every earlier run position, hence is vacant at
the cut immediately before the final run row is consumed. -/
theorem bridge_vacant (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).1 ∉ Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b
        (lastIndex s b).val := by
  have h := Tile.Construction.Passes.Fan.NorthRunRoute.next_vacant p b (lastIndex s b).val
  have he : runPos p b ((lastIndex s b).val+1) = (storeBridge p s b).1 := by
    have hn := count_two b (output s b).1
    have hend := run_end b (output s b).1
    funext a
    fin_cases a <;> simp [runPos,lastIndex,storeBridge,pos] <;> omega
  simpa only [he] using h

/-- The Y−2 source run predecessor belongs to the actual earlier-row prefix. -/
theorem predecessor_occupied (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStoreY (output s b).1 - 2) 2 ∈
      Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (lastIndex s b).val := by
  have h := Tile.Construction.Passes.Fan.NorthRunRoute.previous_occupied p b (lastIndex s b).val
  change nbr (nativeRunMove p s b (lastIndex s b)).1 ym ∈ _ at h
  simpa only [last_predecessor] using h

/-- Source prefix positions discharge target vacancy and the actual Y−2
blocker for the final-run-to-bridge step. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (lastIndex s b).val)
      ⟨nativeRunMove p s b (lastIndex s b),yp,storeBridge p s b⟩ := by
  exact bridge_localStep S hstock hpos p s b _
    (bridge_vacant p s b) (predecessor_occupied p s b)

end Tile.Construction.Passes.Fan.StoreBridge



end

-- source: Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

open Tile.Construction.Passes.Fan.NorthRunReceivers

theorem noBridgeTrue_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 true))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 true)) :
    NoBridgeTrue (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

theorem noBridgeTrue_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (startTile p s b) := by
  cases p <;> apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (startSecondTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (bridgeStartTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (northCornerTile p s b) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeTrue (northRunTile p s b i) := by
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeTrue x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeTrue_startTile, noBridgeTrue_bridgeStartTile,
      noBridgeTrue_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeTrue_northRunTile false s b i
    · exact noBridgeTrue_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeTrue_startTile, noBridgeTrue_startSecondTile,
      noBridgeTrue_bridgeStartTile, noBridgeTrue_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeTrue_northRunTile true s b i
    · exact noBridgeTrue_oddTerminal true s b (a, t) h

/-- The raw terminal coordinate identifies its parity-specific head tile.
Initial rows and run rows have smaller y; all other terminal rows differ in x or z. -/
theorem raw_at_terminal (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (hx : (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ∈ rawStorePiece p s b) :
    t = rawTerminalTile p s b := by
  have hinit (x z : Int) (v : PhysicalTile 3 Label) :
      (pos (storeX p) (sourceStoreY (output s b).1) 2,t) ≠ (pos x (sourceStartY b) z,v) := by
    intro he
    have h := congrFun (congrArg Prod.fst he) (1 : Fin 3)
    change sourceStoreY (output s b).1 = sourceStartY b at h
    have hn := Tile.Construction.Passes.Fan.StoreBridgeReceivers.count_two b (output s b).1
    have hend := run_end b (output s b).1
    omega
  have hrun (i : Fin (northRunCount b (output s b).1)) :
      (runPos p b i.val,northRunTile p s b i) ≠
        (pos (storeX p) (sourceStoreY (output s b).1) 2,t) := by
    intro he
    have h := congrFun (congrArg Prod.fst he) (1 : Fin 3)
    have hi := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  cases p
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((he | he | he) | hr) | ht
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hr
      exact False.elim (hrun i he)
    · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with he | he | he | he | he
      · exact congrArg Prod.snd he
      all_goals
        have h0 := congrFun (congrArg Prod.fst he) (0 : Fin 3)
        norm_num [pos,storeX] at h0
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((he | he) | he | he) | hr) | ht
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · exact False.elim (hinit _ _ _ he)
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hr
      exact False.elim (hrun i he)
    · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with he | he | he | he | he | he
      · exact congrArg Prod.snd he
      all_goals
        have h2 := congrFun (congrArg Prod.fst he) (2 : Fin 3)
        first | change (2 : Int) = 1 at h2 | change (2 : Int) = 0 at h2
        omega

/-- Exact effect of the receiving-face patch at the first terminal coordinate. -/
theorem changed_terminal (p : Parity) (s : State) (b : Bool) :
    changedStoreTile p s b (pos (storeX p) (sourceStoreY (output s b).1) 2)
      (rawTerminalTile p s b) = terminalTile p s b := by
  have hl : pos (storeX p) (sourceStoreY (output s b).1) 2 ≠
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    change sourceStoreY (output s b).1 = sourceStoreY (output s b).1 - 1 at h
    omega
  have hz : pos (storeX p) (sourceStoreY (output s b).1) 2 ≠
      pos 2 (sourceStoreY (output s b).1) 0 := by
    intro he
    have h := congrFun he (2 : Fin 3)
    change (2 : Int) = 0 at h
    omega
  funext e
  simp only [changedStoreTile,hl,hz,false_and,true_and,↓reduceIte]
  cases p <;> simp [rawTerminalTile,terminalTile,tile2] <;> split_ifs <;> rfl

/-- A bridge-true receiving face can only be the first-terminal native patch. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 ym = some (.north (.bridge (transition p s b) 0 true))) :
    x.2 = terminalTile p s b := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noBridgeTrue_rawStorePiece q u c (a,t) hraw
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = terminalTile p s b := by
    subst x
    have hf' := hf
    simp [changedStoreTile,ym,yp,xp,zm] at hf'
    by_cases ha : a = pos (storeX q) (sourceStoreY (output u c).1) 2
    · have htr : transition q u c = transition p s b := by simpa [ha,ym] using hf'
      obtain ⟨hq,hu,hc⟩ := transition_key p q s u b c htr
      subst q; subst u; subst c
      subst a
      have htile := raw_at_terminal p s b t hraw
      subst t
      exact changed_terminal p s b
    · have hface : t ym = some (.north (.bridge (transition p s b) 0 true)) := by
        simpa [ha,ym] using hf'
      exact False.elim (ht ym _ hface)
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp [storeBridge,tile2,ym,yp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The first patched terminal move occurs at Y+1 in the native store. -/
theorem terminal_mem_native (p : Parity) (s : State) (b : Bool) :
    terminalMove p s b ∈ nativeStorePiece p s b := by
  have hraw : (pos (storeX p) (sourceStoreY (output s b).1) 2,rawTerminalTile p s b) ∈
      rawStorePiece p s b := by
    cases p <;> simp [rawStorePiece,evenTerminal,oddTerminal,rawTerminalTile,transitionOf,storeX]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  have hs : northShift (sourceStoreY (output s b).1)
      (pos (storeX p) (sourceStoreY (output s b).1) 2) =
      pos (storeX p) (sourceStoreY (output s b).1 + 1) 2 := by simp [northShift,pos]
  simp [hs,changed_terminal,terminalMove]

end Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers



end

-- source: Tile.Construction.Passes.Fan.StoreTerminalEntryExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreTerminalEntryExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

theorem noBridgeTrue_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ tr, g₁ ≠ .north (.bridge tr 0 true))
    (h₂ : ∀ tr, g₂ ≠ .north (.bridge tr 0 true)) :
    NoBridgeTrue (tile2 d₁ g₁ d₂ g₂) := by
  intro e tr
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ tr (Option.some.inj h)
  · exact fun h => h₂ tr (Option.some.inj h)
  · simp

theorem noBridgeTrue_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeTrue (returnTile p s b i) := by
  intro e tr
  simp only [returnTile]
  split_ifs <;> simp

theorem noBridgeTrue_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoBridgeTrue (changedReturnTile p s b i) := by
  intro e tr
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noBridgeTrue_returnTile p s b i e tr

theorem noBridgeTrue_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeTrue t) :
    NoBridgeTrue (changedLoTile p s b q t) := by
  intro e tr
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e tr

theorem noBridgeTrue_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noBridgeTrue_tile2 <;> intro tr <;> simp

theorem noBridgeTrue_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noBridgeTrue_tile2 <;> intro tr <;> simp

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the bridge-zero outgoing port label on every face. -/
theorem noBridgeTrue_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noBridgeTrue_changedReturnTile p s b i
    · apply noBridgeTrue_tile2 <;> intro tr <;> simp
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noBridgeTrue_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude bridge-zero outgoing port on every face. -/
theorem noBridgeTrue_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoBridgeTrue x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noBridgeTrue_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoBridgeTrue t := by
      cases p
      · exact noBridgeTrue_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noBridgeTrue_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noBridgeTrue_changedLoTile p s b q t ht

theorem noBridgeTrue_forkTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeTrue (forkTile p s b) := by
  intro e tr
  simp only [forkTile]
  split_ifs <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noBridgeTrue (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoBridgeTrue (roleTile p r) := by
  intro e tr
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.bridge tr 0 true))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 true))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.bridge tr 0 true))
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
              none i (.north (.bridge tr 0 true)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (.bridge tr 0 true)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noBridgeTrue (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoBridgeTrue x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels do not carry full-transition bridge-zero outgoing port. -/
theorem reader_noBridgeTrue (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoBridgeTrue x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  cases r <;> simp only [readerTile] <;> split_ifs <;> simp

/-- Excursion ports use their own label constructor. -/
theorem excursion_noBridgeTrue (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoBridgeTrue x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e tr
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.StoreTerminalEntryExclusion



end

-- source: Tile.Construction.Passes.Fan.StoreTerminalEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreTerminalEntry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

open Tile.Construction.Passes.Fan.StoreTerminalEntryExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The outgoing bridge-zero face identifies the native first-terminal tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t ym = some (.north (.bridge (transition p s b) 0 true))) :
    t = terminalTile p s b := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noBridgeTrue q u c (x,t) hreader _ _ hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noBridgeTrue q u c (x,t) he _ (transition p s b) hf)
      · exact False.elim (noBridgeTrue_nativeReturnPiece q u c (x,t) hr _ (transition p s b) hf)
    · exact False.elim (guide_noBridgeTrue q (nextState u c) (x,t) hg _ (transition p s b) hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noBridgeTrue_forkTile q u c _ (transition p s b) hf)

/-- The exact first-terminal move occurs in its source station. -/
theorem terminal_mem_station (p : Parity) (s : State) (b : Bool) :
    terminalTile p s b ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(terminalMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact terminal_mem_native p s b

/-- The station stock has exactly the first-terminal receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre ym (some (.north (.bridge (transition p s b) 0 true))) =
      {terminalTile p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨terminal_mem_station p s b,by cases p <;> simp [terminalTile,tile2,ym,yp,xp,zm]⟩

/-- Shared launchers and release routes cannot receive the outgoing bridge-zero port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre ym (some (.north (.bridge (transition p s b) 0 true))) =
      {terminalTile p s b} := by
  let e := ym
  let g : Option Label := some (.north (.bridge (transition p s b) 0 true))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeTrue q r e (transition p s b) hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (.bridge (transition p s b) 0 true)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

open Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.Construction.Passes.Fan.StoreBridgeReceivers

theorem terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove p s b).1 ∉ occupied)
    (hback : pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge p s b,yp,terminalMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    fin_cases a <;>
      simp [storeBridge,terminalMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,yp,
          pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ yp (.north (.bridge (transition p s b) 0 true))
    · simp [storeBridge,tile2,yp,ym]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = ym
    · subst e
      left
      have hprev : nbr (storeBridge p s b).1 ym =
          pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := by
        funext a
        fin_cases a <;>
          simp [storeBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,ym,
              pos] <;> omega
      exact hprev.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [storeBridge,tile2,hb,he]

/-- Even bridge-to-first-terminal edge, with the last run row blocking ym. -/
theorem localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove false s b).1 ∉ occupied)
    (hback : pos 0 (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge false s b,yp,terminalMove false s b⟩ :=
  terminal_localStep S hstock hpos false s b occupied hfresh hback

/-- Odd bridge-to-first-terminal edge, whose target retains its downward output. -/
theorem localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (terminalMove true s b).1 ∉ occupied)
    (hback : pos (-1) (sourceStoreY (output s b).1 - 1) 2 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeBridge true s b,yp,terminalMove true s b⟩ :=
  terminal_localStep S hstock hpos true s b occupied hfresh hback

theorem terminal_vacant (p : Parity) (s : State) (b : Bool) :
    (terminalMove p s b).1 ∉ Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b
        (northRunCount b (output s b).1) := by
  have h := Tile.Construction.Passes.Fan.NorthRunRoute.next_vacant p b
      (northRunCount b (output s b).1)
  have he : runPos p b (northRunCount b (output s b).1 + 1) = (terminalMove p s b).1 := by
    have hend := run_end b (output s b).1
    funext a
    fin_cases a <;> simp [runPos,terminalMove,pos] <;> omega
  simpa only [he] using h

theorem last_occupied (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∈
      Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (northRunCount b (output s b).1) := by
  apply Finset.mem_insert_of_mem
  refine Finset.mem_image.mpr ⟨(lastIndex s b).val,Finset.mem_range.mpr (lastIndex s b).isLt,?_⟩
  exact last_position p s b

/-- Source prefix geometry discharges both premises for the even terminal entry. -/
theorem source_localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Fan.NorthRunRoute.occupied false b (northRunCount b (output s b).1))
      ⟨storeBridge false s b,yp,terminalMove false s b⟩ :=
  localStep_even S hstock hpos s b _ (terminal_vacant false s b) (last_occupied false s b)

/-- Source prefix geometry discharges both premises for the odd terminal entry. -/
theorem source_localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Fan.NorthRunRoute.occupied true b (northRunCount b (output s b).1))
      ⟨storeBridge true s b,yp,terminalMove true s b⟩ :=
  localStep_odd S hstock hpos s b _ (terminal_vacant true s b) (last_occupied true s b)

end Tile.Construction.Passes.Fan.StoreTerminalEntry



end

-- source: Tile.Construction.Passes.Fan.TerminalTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

theorem noTail_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b k, g₁ ≠ .north (port p s b k))
    (h₂ : ∀ p s b k, g₂ ≠ .north (port p s b k)) :
    NoTail (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b k (Option.some.inj h)
  · exact fun h => h₂ p s b k (Option.some.inj h)
  · simp

theorem noTail_startTile (p : Parity) (s : State) (b : Bool) :
    NoTail (startTile p s b) := by
  cases p <;> apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

theorem noTail_startSecond (p : Parity) (s : State) (b : Bool) :
    NoTail (startSecondTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

theorem noTail_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoTail (bridgeStartTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

theorem noTail_northCorner (p : Parity) (s : State) (b : Bool) :
    NoTail (northCornerTile p s b) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

theorem noTail_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoTail (northRunTile p s b i) := by
  apply noTail_tile2 <;> intro q u c k <;> cases q <;> simp [port]

theorem even_receiver (p : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ evenTerminal false u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    false = p ∧ u = s ∧ c = b ∧ x = rawNextMove p s b k := by
  cases p <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  all_goals
    obtain ⟨_,hu,hc⟩ := transition_key false false s u b c hf
    subst u; subst c
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem odd_receiver (p : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ oddTerminal true u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    true = p ∧ u = s ∧ c = b ∧ x = rawNextMove p s b k := by
  cases p <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  all_goals
    obtain ⟨_,hu,hc⟩ := transition_key true true s u b c hf
    subst u; subst c
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- The receiving face recovers exactly the source suffix move and its parameters. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : Position 3 × PhysicalTile 3 Label)
        (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) : q = p ∧ u = s ∧ c = b ∧ x =
        rawNextMove p s b k := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hr) | ht
    · exact False.elim (noTail_startTile false u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_bridgeStart false u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_northCorner false u c (receiveDir p k) p s b k hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noTail_northRun false u c i (receiveDir p k) p s b k hf)
    · exact even_receiver p s u b c k hk x ht hf
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hr) | ht
    · exact False.elim (noTail_startTile true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_startSecond true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_bridgeStart true u c (receiveDir p k) p s b k hf)
    · exact False.elim (noTail_northCorner true u c (receiveDir p k) p s b k hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noTail_northRun true u c i (receiveDir p k) p s b k hf)
    · exact odd_receiver p s u b c k hk x ht hf

/-- Native patches cannot introduce a suffix input port. -/
theorem changed_face (q p : Parity) (u s : State) (c b : Bool) (k : Nat)
    (a : Position 3) (t : PhysicalTile 3 Label)
    (hf : changedStoreTile q u c a t (receiveDir p k) = some (.north (port p s b k))) :
    t (receiveDir p k) = some (.north (port p s b k)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> cases p <;> simp_all [port]

/-- The canonical physical target is identified including its final patch. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (k : Nat) (hk : k < count p) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 (receiveDir p k) = some (.north (port p s b k))) :
    x.2 = (nextMove p s b k).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nextMove p s b k).2 := by
    subst x
    have hfraw := changed_face q p u s c b k a t hf
    obtain ⟨hq,hu,hc,he⟩ := raw_receiver p q s u b c k hk (a,t) hraw hfraw
    subst q; subst u; subst c
    exact congrArg (fun m : PhysicalMove 3 Label => changedStoreTile p s b m.1 m.2) he
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      simp only [storeBridge,tile2] at hf
      split_ifs at hf <;> cases p <;> simp_all [port]
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- Exact source membership for each bounded suffix target. -/
theorem next_mem_native (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : nextMove p s b k ∈ nativeStorePiece p s b := by
  have hraw : rawNextMove p s b k ∈ rawStorePiece p s b := by
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals simp [rawNextMove,rawStorePiece,evenTerminal,oddTerminal,transitionOf]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  by_cases hb : (rawNextMove p s b k).1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false]
    right
    simp [nextMove,hb]
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false]
    rfl

end Tile.Construction.Passes.Fan.TerminalTailReceivers



end

-- source: Tile.Construction.Passes.Fan.TerminalSecondReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalSecondReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

theorem noSecond_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoSecond (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noSecond_startTile (p : Parity) (s : State) (b : Bool) :
    NoSecond (startTile p s b) := by
  cases p <;> apply noSecond_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noSecond_startSecond (p : Parity) (s : State) (b : Bool) :
    NoSecond (startSecondTile p s b) := by
  apply noSecond_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noSecond_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoSecond (bridgeStartTile p s b) := by
  apply noSecond_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noSecond_northCorner (p : Parity) (s : State) (b : Bool) :
    NoSecond (northCornerTile p s b) := by
  apply noSecond_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noSecond_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoSecond (northRunTile p s b i) := by
  apply noSecond_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem even_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal false u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key false false s u b c hf
    subst u; subst c
    rfl
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf

theorem odd_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal true u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key true true s u b c hf
    subst u; subst c
    rfl

/-- The receiving face recovers exactly the third source terminal move. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hr) | ht
    · exact False.elim (noSecond_startTile false u c (receiveDir p) p s b hf)
    · exact False.elim (noSecond_bridgeStart false u c (receiveDir p) p s b hf)
    · exact False.elim (noSecond_northCorner false u c (receiveDir p) p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noSecond_northRun false u c i (receiveDir p) p s b hf)
    · exact even_receiver p s u b c x ht hf
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hr) | ht
    · exact False.elim (noSecond_startTile true u c (receiveDir p) p s b hf)
    · exact False.elim (noSecond_startSecond true u c (receiveDir p) p s b hf)
    · exact False.elim (noSecond_bridgeStart true u c (receiveDir p) p s b hf)
    · exact False.elim (noSecond_northCorner true u c (receiveDir p) p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noSecond_northRun true u c i (receiveDir p) p s b hf)
    · exact odd_receiver p s u b c x ht hf

/-- The third row misses every patch site, by x in the even case and z in the odd case. -/
theorem changed_next (q p : Parity) (u s : State) (c b : Bool) :
    changedStoreTile q u c (rawNextMove p s b).1 (rawNextMove p s b).2 = (rawNextMove p s b).2 := by
  have hs (y : Int) : (rawNextMove p s b).1 ≠ pos (storeX q) y 2 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p <;> cases q
    all_goals first | (change (2 : Int) = 0 at h0; omega) |
      (change (2 : Int) = -1 at h0; omega) | (change (1 : Int) = 2 at h2; omega)
  have hd (y : Int) : (rawNextMove p s b).1 ≠ pos 2 y 0 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p
    · change (2 : Int) = 0 at h2; omega
    · change (1 : Int) = 0 at h2; omega
  funext e
  simp [changedStoreTile,hs,hd]

/-- No native patch introduces either second-terminal port. -/
theorem changed_face (q p : Parity) (u s : State) (c b : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label)
    (hf : changedStoreTile q u c a t (receiveDir p) = some (.north (port p s b))) :
    t (receiveDir p) = some (.north (port p s b)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> cases p <;> simp_all [port]

/-- Native receiving types coincide with the unpatched third terminal tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x.2 = (nextMove p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nextMove p s b).2 := by
    subst x
    have hfraw := changed_face q p u s c b a t hf
    have he := raw_receiver p q s u b c (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    exact changed_next q p u s c b
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      cases p <;> simp [storeBridge,tile2,receiveDir,port,xm,ym,yp,zp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The next source move appears in the actual native store after translation. -/
theorem next_mem_native (p : Parity) (s : State) (b : Bool) :
    nextMove p s b ∈ nativeStorePiece p s b := by
  have hraw : rawNextMove p s b ∈ rawStorePiece p s b := by
    cases p <;> simp [rawNextMove,rawStorePiece,evenTerminal,oddTerminal,transitionOf]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  have hs : northShift (sourceStoreY (output s b).1) (rawNextMove p s b).1 =
      (nextMove p s b).1 := by
    cases p <;> simp [northShift,rawNextMove,nextMove,pos]
  have ht := changed_next p p s s b b
  by_cases hb : (rawNextMove p s b).1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · have h0 := congrFun hb (0 : Fin 3)
    have h2 := congrFun hb (2 : Fin 3)
    cases p
    · change (2 : Int) = 0 at h0; omega
    · change (1 : Int) = 2 at h2; omega
  · simp [hb,hs,ht,nextMove]

end Tile.Construction.Passes.Fan.TerminalSecondReceivers



end

-- source: Tile.Construction.Passes.Fan.TerminalFirstReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalFirstReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StoreStart

theorem noFirst_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoFirst (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noFirst_startTile (p : Parity) (s : State) (b : Bool) :
    NoFirst (startTile p s b) := by
  cases p <;> apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noFirst_startSecond (p : Parity) (s : State) (b : Bool) :
    NoFirst (startSecondTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noFirst_bridgeStart (p : Parity) (s : State) (b : Bool) :
    NoFirst (bridgeStartTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noFirst_northCorner (p : Parity) (s : State) (b : Bool) :
    NoFirst (northCornerTile p s b) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem noFirst_northRun (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : NoFirst (northRunTile p s b i) := by
  apply noFirst_tile2 <;> intro q u c <;> cases q <;> simp [port]

theorem even_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ evenTerminal false u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key false false s u b c hf
    subst u; subst c
    rfl
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf

theorem odd_receiver (p : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ oddTerminal true u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases p
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
  · simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [receiveDir,port,tile2,xm,xp,yp,ym,zp,zm] at hf
    obtain ⟨_,hu,hc⟩ := transition_key true true s u b c hf
    subst u; subst c
    rfl

/-- The receiving face recovers exactly the second source terminal move. -/
theorem raw_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ rawStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x = rawNextMove p s b := by
  cases q
  · simp only [rawStorePiece,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hr) | ht
    · exact False.elim (noFirst_startTile false u c _ p s b hf)
    · exact False.elim (noFirst_bridgeStart false u c _ p s b hf)
    · exact False.elim (noFirst_northCorner false u c _ p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noFirst_northRun false u c i _ p s b hf)
    · exact even_receiver p s u b c x ht hf
  · simp only [rawStorePiece,↓reduceIte,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl | rfl) | rfl | rfl) | hr) | ht
    · exact False.elim (noFirst_startTile true u c _ p s b hf)
    · exact False.elim (noFirst_startSecond true u c _ p s b hf)
    · exact False.elim (noFirst_bridgeStart true u c _ p s b hf)
    · exact False.elim (noFirst_northCorner true u c _ p s b hf)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact False.elim (noFirst_northRun true u c i _ p s b hf)
    · exact odd_receiver p s u b c x ht hf

/-- The second row misses every patch site, by x in the even case and z in the odd case. -/
theorem changed_next (q p : Parity) (u s : State) (c b : Bool) :
    changedStoreTile q u c (rawNextMove p s b).1 (rawNextMove p s b).2 = (rawNextMove p s b).2 := by
  have hs (y : Int) : (rawNextMove p s b).1 ≠ pos (storeX q) y 2 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p <;> cases q
    all_goals first | (change (1 : Int) = 0 at h0; omega) |
      (change (1 : Int) = -1 at h0; omega) | (change (1 : Int) = 2 at h2; omega)
  have hd (y : Int) : (rawNextMove p s b).1 ≠ pos 2 y 0 := by
    intro he
    have h0 := congrFun he (0 : Fin 3)
    have h2 := congrFun he (2 : Fin 3)
    cases p
    · change (1 : Int) = 2 at h0; omega
    · change (1 : Int) = 0 at h2; omega
  funext e
  simp [changedStoreTile,hs,hd]

/-- No native patch introduces either first-terminal port. -/
theorem changed_face (q p : Parity) (u s : State) (c b : Bool)
    (a : Position 3) (t : PhysicalTile 3 Label)
    (hf : changedStoreTile q u c a t (receiveDir p) = some (.north (port p s b))) :
    t (receiveDir p) = some (.north (port p s b)) := by
  simp only [changedStoreTile] at hf
  split_ifs at hf <;> cases p <;> simp_all [port]

/-- Native receiving types coincide with the unpatched second terminal tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ nativeStorePiece q u c)
    (hf : x.2 (receiveDir p) = some (.north (port p s b))) : x.2 = (nextMove p s b).2 := by
  obtain ⟨⟨a,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have htranslated (he : x =
      (northShift (sourceStoreY (output u c).1) a,changedStoreTile q u c a t)) :
      x.2 = (nextMove p s b).2 := by
    subst x
    have hfraw := changed_face q p u s c b a t hf
    have he := raw_receiver p q s u b c (a,t) hraw hfraw
    have ha := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    dsimp only at ha ht
    rw [ha,ht]
    exact changed_next q p u s c b
  by_cases hb : a = pos (storeX q) (sourceStoreY (output u c).1) 2
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with he | he
    · subst x
      cases p <;> simp [storeBridge,tile2,receiveDir,port,xm,ym,yp,zp] at hf
    · apply htranslated
      simpa only [hb] using he
  · simp only [hb,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    exact htranslated hpart

/-- The next source move appears in the actual native store after translation. -/
theorem next_mem_native (p : Parity) (s : State) (b : Bool) :
    nextMove p s b ∈ nativeStorePiece p s b := by
  have hraw : rawNextMove p s b ∈ rawStorePiece p s b := by
    cases p <;> simp [rawNextMove,rawStorePiece,evenTerminal,oddTerminal,transitionOf]
  apply List.mem_flatMap.mpr
  refine ⟨_,hraw,?_⟩
  have hs : northShift (sourceStoreY (output s b).1) (rawNextMove p s b).1 =
      (nextMove p s b).1 := by
    cases p <;> simp [northShift,rawNextMove,nextMove,pos]
  have ht := changed_next p p s s b b
  by_cases hb : (rawNextMove p s b).1 = pos (storeX p) (sourceStoreY (output s b).1) 2
  · have h0 := congrFun hb (0 : Fin 3)
    have h2 := congrFun hb (2 : Fin 3)
    cases p
    · change (1 : Int) = 0 at h0; omega
    · change (1 : Int) = 2 at h2; omega
  · simp [hb,hs,ht,nextMove]

end Tile.Construction.Passes.Fan.TerminalFirstReceivers



end

-- source: Tile.Construction.Passes.Fan.TerminalTailExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTailExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.TerminalTailReceivers

theorem noTail_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b k, g₁ ≠ .north (port p s b k))
    (h₂ : ∀ p s b k, g₂ ≠ .north (port p s b k)) :
    NoTail (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b k (Option.some.inj h)
  · exact fun h => h₂ p s b k (Option.some.inj h)
  · simp

theorem noTail_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoTail (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> cases q <;> simp [port]

theorem noTail_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoTail (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> first | exact noTail_returnTile p s b i e q st bit k | (cases q <;> simp [port])

theorem noTail_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoTail t) :
    NoTail (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit k | (cases r <;> simp [port])

theorem noTail_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoTail x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]

theorem noTail_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoTail x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the terminal suffix port label on every face. -/
theorem noTail_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoTail x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noTail_changedReturnTile p s b i
    · apply noTail_tile2 <;> intro q st bit k <;> cases q <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noTail_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude terminal suffix port on every face. -/
theorem noTail_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoTail x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noTail_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoTail t := by
      cases p
      · exact noTail_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noTail_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noTail_changedLoTile p s b q t ht

theorem noTail_forkTile (p : Parity) (s : State) (b : Bool) :
    NoTail (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noTail (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoTail (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit k))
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
              none i (.north (port q st bit k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noTail (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoTail x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels exclude both remaining terminal suffix ports on all faces. -/
theorem reader_noTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoTail x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  cases r <;> simp only [readerTile] <;> split_ifs <;> cases q <;> simp [port]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoTail x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.TerminalTailExclusion



end

-- source: Tile.Construction.Passes.Fan.TerminalSecondExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalSecondExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.TerminalSecondReceivers

theorem noSecond_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoSecond (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noSecond_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoSecond (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> cases q <;> simp [port]

theorem noSecond_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoSecond (changedReturnTile p s b i) := by
  intro e q st bit
  simp only [changedReturnTile]
  split_ifs <;> first | exact noSecond_returnTile p s b i e q st bit | (cases q <;> simp [port])

theorem noSecond_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoSecond t) :
    NoSecond (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit | (cases r <;> simp [port])

theorem noSecond_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoSecond x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]

theorem noSecond_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoSecond x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the second terminal port label on every face. -/
theorem noSecond_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoSecond x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSecond_changedReturnTile p s b i
    · apply noSecond_tile2 <;> intro q st bit <;> cases q <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSecond_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude second terminal port on every face. -/
theorem noSecond_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoSecond x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSecond_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoSecond t := by
      cases p
      · exact noSecond_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noSecond_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noSecond_changedLoTile p s b q t ht

theorem noSecond_forkTile (p : Parity) (s : State) (b : Bool) :
    NoSecond (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noSecond (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoSecond (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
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
              none i (.north (port q st bit)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noSecond (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoSecond x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels exclude both second interior terminal ports on all faces. -/
theorem reader_noSecond (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoSecond x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  cases r <;> simp only [readerTile] <;> split_ifs <;> cases q <;> simp [port]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noSecond (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoSecond x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.TerminalSecondExclusion



end

-- source: Tile.Construction.Passes.Fan.TerminalFirstExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalFirstExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.TerminalFirstReceivers

theorem noFirst_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ p s b, g₁ ≠ .north (port p s b))
    (h₂ : ∀ p s b, g₂ ≠ .north (port p s b)) :
    NoFirst (tile2 d₁ g₁ d₂ g₂) := by
  intro e p s b
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ p s b (Option.some.inj h)
  · exact fun h => h₂ p s b (Option.some.inj h)
  · simp

theorem noFirst_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoFirst (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> cases q <;> simp [port]

theorem noFirst_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoFirst (changedReturnTile p s b i) := by
  intro e q st bit
  simp only [changedReturnTile]
  split_ifs <;> first | exact noFirst_returnTile p s b i e q st bit | (cases q <;> simp [port])

theorem noFirst_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoFirst t) :
    NoFirst (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> first | exact ht e r st bit | (cases r <;> simp [port])

theorem noFirst_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoFirst x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noFirst_tile2 <;> intro q st bit <;> cases q <;> simp [port]

theorem noFirst_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoFirst x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noFirst_tile2 <;> intro q st bit <;> cases q <;> simp [port]

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the first terminal port label on every face. -/
theorem noFirst_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoFirst x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noFirst_changedReturnTile p s b i
    · apply noFirst_tile2 <;> intro q st bit <;> cases q <;> simp [port]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noFirst_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude first terminal port on every face. -/
theorem noFirst_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoFirst x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noFirst_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoFirst t := by
      cases p
      · exact noFirst_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noFirst_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noFirst_changedLoTile p s b q t ht

theorem noFirst_forkTile (p : Parity) (s : State) (b : Bool) :
    NoFirst (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all [port]

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noFirst (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoFirst (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (port q st bit))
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
              none i (.north (port q st bit)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.north (port q st bit)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noFirst (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoFirst x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- Reader labels exclude both first interior terminal ports on all faces. -/
theorem reader_noFirst (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoFirst x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  cases r <;> simp only [readerTile] <;> split_ifs <;> cases q <;> simp [port]

/-- Excursion ports use their own label constructor. -/
theorem excursion_noFirst (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoFirst x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.TerminalFirstExclusion



end

-- source: Tile.Construction.Passes.Fan.TerminalFirst
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalFirst

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalFirstReceivers

open Tile.Construction.Passes.Fan.TerminalFirstExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The first terminal port identifies the native second terminal tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (receiveDir p) = some (.north (port p s b))) :
    t = (nextMove p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noFirst q u c (x,t) hreader _ p s b hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noFirst q u c (x,t) he _ p s b hf)
      · exact False.elim (noFirst_nativeReturnPiece q u c (x,t) hr _ p s b hf)
    · exact False.elim (guide_noFirst q (nextState u c) (x,t) hg _ p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noFirst_forkTile q u c _ p s b hf)

/-- The exact second terminal move occurs in its source station. -/
theorem next_mem_station (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nextMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact next_mem_native p s b

/-- The station stock has exactly the second terminal receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨next_mem_station p s b,by cases p <;> simp [nextMove,rawNextMove,receiveDir,port,tile2,
        xp,xm,zp]⟩

/-- Shared launchers and release routes cannot receive the first terminal interior port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  let e := receiveDir p
  let g : Option Label := some (.north (port p s b))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noFirst q r e p s b hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

theorem first_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b).1 ∉ occupied)
    (hback : (storeBridge p s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨terminalMove p s b,out p,nextMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    cases p <;> fin_cases a <;>
      simp [terminalMove,nextMove,storeX,out,nbr,Position.translate,Direction.step,
          AxisSign.coefficient,xp,zm,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p) (.north (port p s b))
    · cases p <;> simp [terminalMove,terminalTile,out,port,tile2,ym,xp,zm]
    · cases p
      · exact canonical_fibre false s b
      · exact canonical_fibre true s b
  · intro e he
    by_cases hb : e = ym
    · subst e
      left
      have hprev : nbr (terminalMove p s b).1 ym = (storeBridge p s b).1 := by
        funext a
        fin_cases a <;>
          simp [terminalMove,storeBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
              ym,pos] <;> omega
      exact hprev.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp_all [terminalMove,terminalTile,tile2,out]

/-- Even first terminal row moves east to the evenJog-0 receiver. -/
theorem localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove false s b).1 ∉ occupied) (hback : (storeBridge false s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨terminalMove false s b,xp,nextMove false s b⟩ :=
  first_localStep S hstock hpos false s b occupied hfresh hback

/-- Odd first terminal row moves down to the oddRepair-0 receiver. -/
theorem localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove true s b).1 ∉ occupied) (hback : (storeBridge true s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨terminalMove true s b,zm,nextMove true s b⟩ :=
  first_localStep S hstock hpos true s b occupied hfresh hback

/-- The second row leaves the earlier store column: by x when even, by z when odd. -/
theorem next_vacant (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).1 ∉ occupied p s b := by
  have hn (y : Int) : (nextMove p s b).1 ≠ pos (storeX p) y 2 := by
    intro he
    cases p
    · have h := congrFun he (0 : Fin 3)
      change (1 : Int) = 0 at h; omega
    · have h := congrFun he (2 : Fin 3)
      change (1 : Int) = 2 at h; omega
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ he
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
  exact hn _ he.symm

/-- Source-prefix geometry discharges the even first interior step. -/
theorem source_localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied false s b)
      ⟨terminalMove false s b,xp,nextMove false s b⟩ :=
  localStep_even S hstock hpos s b _ (next_vacant false s b) (Finset.mem_insert_self _ _)

/-- Source-prefix geometry discharges the odd first interior step. -/
theorem source_localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied true s b)
      ⟨terminalMove true s b,zm,nextMove true s b⟩ :=
  localStep_odd S hstock hpos s b _ (next_vacant true s b) (Finset.mem_insert_self _ _)

end Tile.Construction.Passes.Fan.TerminalFirst



end

-- source: Tile.Construction.Passes.Fan.TerminalSecond
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalSecond

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalSecondReceivers

open Tile.Construction.Passes.Fan.TerminalSecondExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The second terminal port identifies the native third terminal tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (receiveDir p) = some (.north (port p s b))) :
    t = (nextMove p s b).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noSecond q u c (x,t) hreader (receiveDir p) p s b hf)
          · exact native_receiver p q s u b c (x,t) hstore hf
        · exact False.elim (excursion_noSecond q u c (x,t) he (receiveDir p) p s b hf)
      · exact False.elim (noSecond_nativeReturnPiece q u c (x,t) hr (receiveDir p) p s b hf)
    · exact False.elim (guide_noSecond q (nextState u c) (x,t) hg (receiveDir p) p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noSecond_forkTile q u c (receiveDir p) p s b hf)

/-- The exact third terminal move occurs in its source station. -/
theorem next_mem_station (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nextMove p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact next_mem_native p s b

/-- The station stock has exactly the third terminal receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨next_mem_station p s b,by cases p <;> simp [nextMove,rawNextMove,receiveDir,port,tile2,
        xp,xm,zp]⟩

/-- Shared launchers and release routes cannot receive the second terminal interior port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre (receiveDir p) (some (.north (port p s b))) =
      {(nextMove p s b).2} := by
  let e := receiveDir p
  let g : Option Label := some (.north (port p s b))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noSecond q r e p s b hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

theorem second_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b).1 ∉ occupied)
    (hback : (terminalMove p s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b,out p,nextMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    cases p <;> fin_cases a <;>
      simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,nextMove,
          storeX,out,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,zm,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p) (.north (port p s b))
    · cases p <;> simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,out,port,tile2,ym,xp,xm,zp,
        zm]
    · cases p
      · exact canonical_fibre false s b
      · exact canonical_fibre true s b
  · intro e he
    by_cases hb : e = back p
    · subst e
      left
      have hprev : nbr (currentMove p s b).1 (back p) = (terminalMove p s b).1 := by
        funext a
        cases p <;> fin_cases a <;>
          simp [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,back,
              terminalMove,storeX,zp,xm,nbr,Position.translate,Direction.step,AxisSign.coefficient,
              ym,pos] <;> omega
      exact hprev.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp_all
                      [currentMove,Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
          Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,tile2,out,back]

/-- Even second terminal row moves east to the evenJog-1 receiver. -/
theorem localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove false s b).1 ∉ occupied) (hback : (terminalMove false s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove false s b,xp,nextMove false s b⟩ :=
  second_localStep S hstock hpos false s b occupied hfresh hback

/-- Odd second terminal row moves east to the oddRepair-1 receiver. -/
theorem localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove true s b).1 ∉ occupied) (hback : (terminalMove true s b).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove true s b,xp,nextMove true s b⟩ :=
  second_localStep S hstock hpos true s b occupied hfresh hback

/-- The third tile has x distinct from every earlier occupied source row. -/
theorem next_vacant (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).1 ∉ occupied p s b := by
  have hn (y z : Int) : (nextMove p s b).1 ≠ pos (storeX p) y z := by
    intro he
    have h := congrFun he (0 : Fin 3)
    cases p
    · change (2 : Int) = 0 at h; omega
    · change (0 : Int) = -1 at h; omega
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
  exact hn _ _ he.symm

/-- Source-prefix geometry discharges the even second interior step. -/
theorem source_localStep_even (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied false s b)
      ⟨currentMove false s b,xp,nextMove false s b⟩ :=
  localStep_even S hstock hpos s b _ (next_vacant false s b) (Finset.mem_insert_self _ _)

/-- Source-prefix geometry discharges the odd second interior step. -/
theorem source_localStep_odd (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied true s b)
      ⟨currentMove true s b,xp,nextMove true s b⟩ :=
  localStep_odd S hstock hpos s b _ (next_vacant true s b) (Finset.mem_insert_self _ _)

end Tile.Construction.Passes.Fan.TerminalSecond



end

-- source: Tile.Construction.Passes.Fan.TerminalTail
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.Construction.Passes.Fan.TerminalTailExclusion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The terminal suffix port identifies the native terminal suffix tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (receiveDir p k) = some (.north (port p s b k))) :
    t = (nextMove p s b k).2 := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (reader_noTail q u c (x,t) hreader (receiveDir p k) p s b k hf)
          · exact native_receiver p q s u b c k hk (x,t) hstore hf
        · exact False.elim (excursion_noTail q u c (x,t) he (receiveDir p k) p s b k hf)
      · exact False.elim (noTail_nativeReturnPiece q u c (x,t) hr (receiveDir p k) p s b k hf)
    · exact False.elim (guide_noTail q (nextState u c) (x,t) hg (receiveDir p k) p s b k hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noTail_forkTile q u c (receiveDir p k) p s b k hf)

/-- The exact native terminal suffix move occurs in its source station. -/
theorem next_mem_station (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    (nextMove p s b k).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(nextMove p s b k).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact next_mem_native p s b k hk

/-- The station stock has exactly the native terminal suffix receiver on this port. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    stationFamily.fibre (receiveDir p k) (some (.north (port p s b k))) =
      {(nextMove p s b k).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b k hk t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨next_mem_station p s b k hk,?_⟩
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals simp [nextMove,rawNextMove,changedStoreTile,receiveDir,port,tile2,xp,xm,yp,ym,zp,zm]

/-- Shared launchers and release routes cannot receive the terminal suffix port. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    canonicalFanFamily.fibre (receiveDir p k) (some (.north (port p s b k))) =
      {(nextMove p s b k).2} := by
  let e := receiveDir p k
  let g : Option Label := some (.north (port p s b k))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noTail q r e p s b k hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.north (port p s b k)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b k hk

/-- Each remaining terminal edge has its actual patched native target.
This is the terminal-suffix local certificate consumed by nativeStorePiece_route. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p)
    (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b k).1 ∉ occupied)
    (hback : (backMove p s b k).1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b k,out p k,nextMove p s b k⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals funext a; fin_cases a <;>
      simp [currentMove,nextMove,rawNextMove,northShift,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,out,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,xp,zm,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p k) (.north (port p s b k))
    · cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
      all_goals interval_cases k
      all_goals simp [currentMove,nextMove,rawNextMove,changedStoreTile,storeX,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
        out,port,tile2,ym,yp,xp,xm,zp,zm]
    · have he : (out p k).opposite = receiveDir p k := by
        cases p <;> by_cases h : k < 2 <;> simp [out,receiveDir,h,xp,xm,zp,zm,Direction.opposite,
            AxisSign.opposite]
      rw [he]
      exact canonical_fibre p s b k hk
  · intro e he
    by_cases hb : e = back p k
    · subst e
      left
      have hp : nbr (currentMove p s b k).1 (back p k) = (backMove p s b k).1 := by
        cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
        all_goals interval_cases k
        all_goals funext a; fin_cases a <;>
          simp [currentMove,backMove,nextMove,rawNextMove,northShift,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
                Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
            back,nbr,Position.translate,Direction.step,AxisSign.coefficient,xm,zp,pos] <;> omega
      exact hp.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
      all_goals interval_cases k
      all_goals simp_all [currentMove,nextMove,rawNextMove,changedStoreTile,storeX,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
        tile2,out,back,xp,xm,yp,ym,zp,zm]

end Tile.Construction.Passes.Fan.TerminalTail



end

-- source: Tile.Construction.Passes.Fan.TerminalTailRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalTailRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.TerminalTailReceivers

open Tile.Construction.Passes.Fan.TerminalTail

/-- Suffix targets leave the earlier store prefix's x column. -/
theorem initial_vacant (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (nextMove p s b k).1 ∉ initial p s b := by
  have hn (y z : Int) : (nextMove p s b k).1 ≠ pos (storeX p) y z := by
    intro he
    have hx := congrFun he (0 : Fin 3)
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals norm_num [nextMove,rawNextMove,northShift,pos,storeX] at hx
  have hsecond : (nextMove p s b k).1 ≠ (Tile.Construction.Passes.Fan.TerminalSecond.currentMove p s
      b).1 := by
    intro he
    have hx := congrFun he (0 : Fin 3)
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals norm_num [nextMove,rawNextMove,northShift,pos,
      Tile.Construction.Passes.Fan.TerminalSecond.currentMove,
          Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove] at hx
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hsecond he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
  exact hn _ _ he.symm

/-- Each next suffix row differs from every already consumed suffix row. -/
theorem next_vacant (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (nextMove p s b k).1 ∉ occupied p s b k := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact initial_vacant p s b k hk hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hjk := Finset.mem_range.mp hj
  have hx := congrFun he (0 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
  all_goals interval_cases k
  all_goals interval_cases j
  all_goals first
    | solve | norm_num [currentMove,nextMove,rawNextMove,northShift,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove] at hx
    | (change (2 : Int) = 0 at hz; omega)

theorem range_succ (k : Nat) : Finset.range (k+1) = insert k (Finset.range k) := by
  ext j
  simp only [Finset.mem_range,Finset.mem_insert]
  omega

/-- The reverse face always points to a previously occupied terminal row. -/
theorem back_mem (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (backMove p s b k).1 ∈ occupied p s b k := by
  cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp [occupied,initial,backMove,currentMove,range_succ,
    Tile.Construction.Passes.Fan.TerminalSecond.currentMove]

/-- Advancing the route adds exactly its current source tile. -/
theorem occupied_succ (p : Parity) (s : State) (b : Bool) (k : Nat) :
    occupied p s b (k+1) = insert (currentMove p s b k).1 (occupied p s b k) := by
  ext x
  simp [occupied,range_succ,or_assoc,or_left_comm,or_comm]

/-- The source-prefix certificate for each bounded suffix edge. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p s b k)
      ⟨currentMove p s b k,out p k,currentMove p s b (k+1)⟩ := by
  simpa only [currentMove,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,
    Nat.add_sub_cancel] using
    localStep S hstock hpos p s b k hk _ (next_vacant p s b k hk) (back_mem p s b k hk)

/-- Bounded route induction, ending at the patched final terminal row. -/
theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat) (hbound : k+n ≤ count p + 1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p s b k)
      ((List.range' k n).map (currentMove p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ d, LocalStepOK S (canonicalIndex S.tileSet) (occupied p s b k)
        ⟨currentMove p s b k,d,currentMove p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨out p k,source_localStep S hstock hpos p s b k (by omega)⟩
      · have h := ih (k+1) (by omega)
        simpa only [occupied_succ,List.range'_succ,List.map_cons] using h

/-- The remaining terminal suffix, with its true native final tile. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (initial p s b)
      ((List.range' 0 (count p + 1)).map (currentMove p s b)) := by
  simpa [occupied] using range_route S hstock hpos p s b (count p+1) 0 (by omega)

end Tile.Construction.Passes.Fan.TerminalTailRoute



end

-- source: Tile.Construction.Passes.Fan.ExcursionEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Construction.Passes.Fan.ExcursionEntranceExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The source excursion begins immediately below the patched DST. -/
theorem first_point (w : Output) :
    excursionPoint w (firstIndex w) = (2,storedY w.1,-1) := by decide +revert

/-- The entrance port can occur only as the incoming face at index zero. -/
theorem receiver_zero (p : Parity) (s : State) (b : Bool)
    (j : Fin (excursionPoints (output s b)).length)
    (hf : excursionTile p s b j zp = some (.excursion p s b .entrance)) : j.val = 0 := by
  simp only [excursionTile] at hf
  split_ifs at hf
  · have he := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints (output s b)).length) he
    rw [portCode_incoming (output s b) j] at hc
    exact hc
  · have he := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints (output s b)).length) he
    rw [portCode_outgoing (output s b) j] at hc
    change j.val + 1 = 0 at hc
    omega

/-- The first source tile receives the entrance on zp. -/
theorem first_face (p : Parity) (s : State) (b : Bool) :
    excursionTile p s b (firstIndex (output s b)) zp = some (.excursion p s b .entrance) := by
  have hd : toward (excursionPoint (output s b) (firstIndex (output s b)))
      (predecessor (output s b) (firstIndex (output s b))) = zp := by
    rw [first_point]
    simp [predecessor,firstIndex,toward,zp]
    omega
  rw [← hd,incoming_face]
  simp [incoming,firstIndex]

/-- The station stock selects the actual first excursion tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zp = some (.excursion p s b .entrance)) :
    t = excursionTile p s b (firstIndex (output s b)) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfro | hfork
  · rcases List.mem_append.mp hfro with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noExcEntrance_readerPiece q u c (x,t) hreader p s b hf)
          · exact False.elim (noExcEntrance_nativeStorePiece q u c (x,t) hstore p s b hf)
        · obtain ⟨j,_,ht⟩ := List.mem_map.mp he
          have heq := congrArg Prod.snd ht
          change excursionTile q u c j = t at heq
          rw [← heq] at hf ⊢
          obtain ⟨hq,hu,hc⟩ := receiver_label q p u s c b j zp .entrance hf
          subst q; subst u; subst c
          have hj : j = firstIndex (output s b) := Fin.ext (receiver_zero p s b j hf)
          subst j
          rfl
      · exact False.elim (noExcEntrance_nativeReturnPiece q u c (x,t) hr p s b hf)
    · exact False.elim (guide_noExcEntrance q (nextState u c) (x,t) hg p s b hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noExcEntrance_forkTile q u c p s b hf)

/-- Exact receiving fibre in the canonical FAN-local union. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zp (some (.excursion p s b .entrance)) =
      {excursionTile p s b (firstIndex (output s b))} := by
  have hs : stationFamily.fibre zp (some (.excursion p s b .entrance)) =
      {excursionTile p s b (firstIndex (output s b))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.ExcursionJoint.excursion_mem_station p s b _,
          first_face p s b⟩
  have hr : routeRoleFamily.fibre zp (some (.excursion p s b .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noExcEntrance q r p s b hf
  have hb : bfLauncherFamily.fibre zp (some (.excursion p s b .entrance)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- The store-to-excursion edge with the actual native source tile. -/
theorem entry_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (entryMove p s b).1 ∉ occupied)
    (hback : pos 2 (storedY (output s b).1) 1 ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨storeLast p s b,zm,entryMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    cases p <;> fin_cases a <;>
      simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        entryMove,northShift,nbr,Position.translate,Direction.step,AxisSign.coefficient,zm,pos]
    all_goals cases (output s b).1 <;> rfl
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ zm (.excursion p s b .entrance)
    · cases p <;> simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        changedStoreTile,storeX,pos,tile2,zp,zm,yp,ym,xp]
    · exact canonical_fibre p s b
  · intro e he
    by_cases hb : e = zp
    · subst e
      left
      have hp : nbr (storeLast p s b).1 zp = pos 2 (storedY (output s b).1) 1 := by
        funext a
        cases p <;> fin_cases a <;>
          simp [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
                Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
            northShift,nbr,Position.translate,Direction.step,AxisSign.coefficient,zp,pos]
        all_goals cases (output s b).1 <;> rfl
      exact hp.symm ▸ hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      cases p <;> simp_all [storeLast,Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
        Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
            Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
        changedStoreTile,storeX,pos,tile2,zp,zm,yp,ym,xp]

end Tile.Construction.Passes.Fan.ExcursionEntrance



end

-- source: Tile.Construction.Passes.Fan.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.NorthRunReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Start rows lie below every native patch threshold. -/
theorem expand_start (p : Parity) (s : State) (b : Bool) :
    (startMoves p s b).flatMap (expandMove p s b) = startMoves p s b := by
  cases hw : (output s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,storeX,
      sourceStartY,sourceStoreY,pos,hw]

/-- Each run row is below the bridge insertion, retaining its outgoing patch. -/
theorem expand_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    expandMove p s b (rawRunMove p s b i) = [nativeRunMove p s b i] := by
  have hb : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have ht := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hb
  simp only [expandMove,hb,↓reduceIte,patchMove,rawRunMove,shift_run,nativeRunMove]

/-- Exactly the first terminal occurrence inserts the store bridge. -/
theorem expand_terminal (p : Parity) (s : State) (b : Bool) :
    (if p then oddTerminal p s b else evenTerminal p s b).flatMap (expandMove p s b) =
      storeBridge p s b :: terminalMoves p s b := by
  cases p <;> simp [terminalMoves,evenTerminal,oddTerminal,expandMove,storeX,pos]

/-- Native source grammar split into the previously certified route components. -/
theorem nativeStore_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b = startMoves p s b ++
      ((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b)) ++
      storeBridge p s b :: terminalMoves p s b := by
  change ((startMoves p s b ++
      (List.finRange (northRunCount b (output s b).1)).map (rawRunMove p s b)) ++
      (if p then oddTerminal p s b else evenTerminal p s b)).flatMap (expandMove p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (output s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Store start through the first run sentinel, from the last reader position.
The odd case consumes the additional SA2 tile before the common vertical lift. -/
theorem start_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 1 (sourceStartY b) 0}
      (startMoves p s b ++ [Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove p s
          b]) := by
  cases p
  · simp only [startMoves,Bool.false_eq_true,↓reduceIte,List.append_nil,List.cons_append,
      List.nil_append,RouteOK]
    refine ⟨⟨zp,Tile.Construction.Passes.Fan.StoreLift.storeLift_localStep S hstock hpos false s b _
        ?_ ?_⟩,
      ⟨⟨zp,Tile.Construction.Passes.Fan.StoreCorner.storeCorner_localStep S hstock hpos false s b _
          ?_ ?_⟩,
      ⟨⟨yp,Tile.Construction.Passes.Fan.StoreNorthEntry.northEntry_localStep S hstock hpos false s b
          _ ?_ ?_⟩,trivial⟩⟩⟩
    all_goals try dsimp only [Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove]
    all_goals cases b <;> decide
  · simp only [startMoves,↓reduceIte,List.append_nil,List.cons_append,List.nil_append,RouteOK]
    refine ⟨⟨xm,Tile.Construction.Passes.Fan.StoreOddEntry.oddEntry_localStep S hstock hpos s b _ ?_
        ?_⟩,
      ⟨⟨zp,Tile.Construction.Passes.Fan.StoreLift.storeLift_localStep S hstock hpos true s b _ ?_
          ?_⟩,
      ⟨⟨zp,Tile.Construction.Passes.Fan.StoreCorner.storeCorner_localStep S hstock hpos true s b _
          ?_ ?_⟩,
      ⟨⟨yp,Tile.Construction.Passes.Fan.StoreNorthEntry.northEntry_localStep S hstock hpos true s b
          _ ?_ ?_⟩,trivial⟩⟩⟩⟩
    all_goals try dsimp only [Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove]
    all_goals cases b <;> decide

/-- The native terminal list is exactly the source rows used by the checked
entry, two interior steps, and bounded suffix route. -/
theorem terminal_decomposition (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b =
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalMove p s b ::
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove p s b ::
      (List.range' 0 (Tile.Construction.Passes.Fan.TerminalTailReceivers.count p + 1)).map
        (Tile.Construction.Passes.Fan.TerminalTail.currentMove p s b) := by
  cases hw : (output s b).1 <;> cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,patchMove,
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalMove,
      Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalTile,
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalFirstReceivers.rawNextMove,
      Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalSecondReceivers.rawNextMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.count,
      Tile.Construction.Passes.Fan.TerminalTail.currentMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.nextMove,
      Tile.Construction.Passes.Fan.TerminalTailReceivers.rawNextMove,
      List.range',northShift,changedStoreTile,storeX,sourceStoreY,hw,pos,transitionOf]
  all_goals funext e; simp [tile2]; split_ifs <;> rfl

/-- Bridge and terminal components compose at their exact shared source rows.
The final suffix target retains its excursion entrance patch. -/
theorem bridge_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (northRunCount b (output s b).1))
      (storeBridge p s b :: Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers.terminalMove p
          s b ::
       Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove p s b ::
       (List.range' 0 (Tile.Construction.Passes.Fan.TerminalTailReceivers.count p + 1)).map
         (Tile.Construction.Passes.Fan.TerminalTail.currentMove p s b)) := by
  cases p
  · exact ⟨⟨yp,Tile.Construction.Passes.Fan.StoreTerminalEntry.source_localStep_even S hstock hpos s
      b⟩,
      ⟨⟨xp,Tile.Construction.Passes.Fan.TerminalFirst.source_localStep_even S hstock hpos s b⟩,
      ⟨⟨xp,Tile.Construction.Passes.Fan.TerminalSecond.source_localStep_even S hstock hpos s b⟩,
        Tile.Construction.Passes.Fan.TerminalTailRoute.suffix_route S hstock hpos false s b⟩⟩⟩
  · exact ⟨⟨yp,Tile.Construction.Passes.Fan.StoreTerminalEntry.source_localStep_odd S hstock hpos s
      b⟩,
      ⟨⟨zm,Tile.Construction.Passes.Fan.TerminalFirst.source_localStep_odd S hstock hpos s b⟩,
      ⟨⟨xp,Tile.Construction.Passes.Fan.TerminalSecond.source_localStep_odd S hstock hpos s b⟩,
        Tile.Construction.Passes.Fan.TerminalTailRoute.suffix_route S hstock hpos true s b⟩⟩⟩

/-- Native run followed by the complete bridge/terminal continuation.
The terminal base case is the composed source suffix, not a new geometry check. -/
theorem run_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat)
    (hbound : k + n = northRunCount b (output s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b k)
      ((List.range' k n).map (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) ++
        storeBridge p s b :: terminalMoves p s b) := by
  induction n generalizing k with
  | zero =>
    have hk : k = northRunCount b (output s b).1 := by omega
    subst k
    simpa only [List.range',List.map_nil,List.nil_append,terminal_decomposition]
      using bridge_suffix_route S hstock hpos p s b
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = (Tile.Construction.Passes.Fan.StoreBridgeReceivers.lastIndex s b).val := by
        simp only [Tile.Construction.Passes.Fan.StoreBridgeReceivers.lastIndex]
        omega
      rw [List.range'_succ,List.map_cons,List.cons_append]
      refine ⟨⟨yp,?_⟩,?_⟩
      · subst k
        exact Tile.Construction.Passes.Fan.StoreBridge.source_localStep S hstock hpos p s b
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b k))
          ((List.range' (k+1) 0).map (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) ++
            storeBridge p s b :: terminalMoves p s b)
        rw [← Tile.Construction.Passes.Fan.NorthRunRoute.occupied_succ]
        exact ih (k+1) (by omega)
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      refine ⟨⟨yp,?_⟩,?_⟩
      · exact Tile.Construction.Passes.Fan.NorthRunRoute.source_localStep S hstock hpos p s b
          ⟨k,by omega⟩ (by change k + 1 < _; omega)
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b k))
          ((List.range' (k+1) (n+1)).map (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) ++
            storeBridge p s b :: terminalMoves p s b)
        rw [← Tile.Construction.Passes.Fan.NorthRunRoute.occupied_succ]
        exact ih (k+1) (by omega)

/-- The common corner is already placed when the run starts. -/
theorem corner_mem_afterStart (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStartY b) 2 ∈ afterStart p s b := by
  cases p <;> simp [afterStart,Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter,
      startMoves]

/-- Projected native continuation coordinates miss the earlier ground and
vertical start cells. Only parity and the two source height choices matter. -/
theorem continuation_fresh (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ (List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) ++
      storeBridge p s b :: terminalMoves p s b, m.1 ∉ afterStart p s b := by
  have h : ∀ q ∈ ((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) ++
      storeBridge p s b :: terminalMoves p s b).map Prod.fst, q ∉ afterStart p s b := by
    simp only [List.map_append,List.map_map,Function.comp_def,nativeRunMove,rawRunMove]
    cases hw : (output s b).1 <;> cases p <;> cases b <;>
      simp [afterStart,Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter,startMoves,
        List.map_append,List.map_map,nativeRunMove,rawRunMove,runPos,
        terminalMoves,evenTerminal,oddTerminal,patchMove,storeBridge,northShift,
        northRunCount,sourceStartY,sourceStoreY,storeX,hw,pos]
    all_goals
      intro q hq
      rcases hq with ⟨a,rfl⟩ | hq
      all_goals
        try (repeat' rcases hq with hq | hq)
        try subst q
        repeat' constructor
        all_goals
          intro he
          have hy := congrFun he (1 : Fin 3)
          norm_num at hy <;> omega
  intro m hm
  exact h m.1 (List.mem_map.mpr ⟨m,hm,rfl⟩)

/-- Natural and finite indexing enumerate the same complete native run. -/
theorem run_enumeration (p : Parity) (s : State) (b : Bool) :
    (List.range' 0 (northRunCount b (output s b).1)).map
        (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) =
      (List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [Tile.Construction.Passes.Fan.NorthRunRoute.move,nativeRunMove,rawRunMove,northRunTile,
        transitionOf]

/-- The first natural run row is the sentinel checked by start_route. -/
theorem run_zero (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Fan.NorthRunRoute.move p s b 0 =
        Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove p s b := by
  have h := Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.changed_first p p s s b b
    (Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove p s b).2
  apply Prod.ext
  · simp [Tile.Construction.Passes.Fan.NorthRunRoute.move,runPos,
      Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove]
  · simpa [Tile.Construction.Passes.Fan.NorthRunRoute.move,runPos,
      Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove,
      Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstIndex,northRunTile,
          transitionOf] using h

/-- Complete native store route from the last reader blocker, including every
native insertion and patched terminal row. The final DST is the route sentinel. -/
theorem nativeStorePiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 1 (sourceStartY b) 0} (nativeStorePiece p s b) := by
  let n := northRunCount b (output s b).1
  let rest := (List.range' 0 n).map (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) ++
    storeBridge p s b :: terminalMoves p s b
  have hr : RouteOK S (canonicalIndex S.tileSet) {pos (storeX p) (sourceStartY b) 2} rest := by
    simpa only [Tile.Construction.Passes.Fan.NorthRunRoute.occupied,Finset.range_zero,
        Finset.image_empty,
      Finset.insert_empty] using run_terminal_route S hstock hpos p s b n 0 (by omega)
  have hext := Tile.Construction.Passes.Fan.RouteComposition.route_addOccupied S
      (canonicalIndex S.tileSet)
    _ (afterStart p s b) rest hr (by
      simpa only [rest,n,run_enumeration] using continuation_fresh p s b)
  have hset : {pos (storeX p) (sourceStartY b) 2} ∪ afterStart p s b = afterStart p s b := by
    simp [corner_mem_afterStart]
  rw [hset] at hext
  have hn : 0 < n := Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.count_pos b
      (output s b).1
  have hn' : n = (n-1)+1 := by omega
  have hrest : rest = Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove p s b ::
      ((List.range' 1 (n-1)).map (Tile.Construction.Passes.Fan.NorthRunRoute.move p s b) ++
        storeBridge p s b :: terminalMoves p s b) := by
    dsimp only [rest]
    rw [hn',List.range'_succ,List.map_cons,List.cons_append,run_zero]
    simp
  rw [hrest] at hext
  have h := Tile.Construction.Passes.Fan.RouteComposition.route_splice S (canonicalIndex S.tileSet)
    {pos 1 (sourceStartY b) 0} (startMoves p s b)
    (Tile.Construction.Passes.Fan.StoreNorthEntryReceivers.firstMove p s b) _
    (start_route S hstock hpos p s b) hext
  rw [← hrest] at h
  simpa only [nativeStore_decomposition,rest,n,run_enumeration,List.append_assoc] using h

end Tile.Construction.Passes.Fan.StoreRoute



end

-- source: Tile.Construction.Passes.Fan.StationCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.StoreEntryRoute

open Tile.Construction.Passes.Fan.StoreRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.Positions

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The source reader positions, independent of state labels. -/
theorem reader_positions (p : Parity) (s : State) (b : Bool) :
    (readerPiece p s b).map Prod.fst = readerPositions b := by
  rfl

theorem occupiedAfter_positions (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    occupiedAfter A xs = (xs.map Prod.fst).foldl (fun acc q => insert q acc) A := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => simpa [occupiedAfter] using ih (insert x.1 A)

theorem reader_occupied (p : Parity) (s : State) (b : Bool) :
    occupiedAfter (readerInitial b) (readerPiece p s b) = readerOccupied b := by
  rw [occupiedAfter_positions, reader_positions]
  rfl

/-- The last reader cell is the unique native-store start predecessor. -/
theorem store_back_reader (p : Parity) (s : State) (b : Bool) :
    pos 1 (sourceStartY b) 0 ∈
      occupiedAfter (readerInitial b) (readerPiece p s b) := by
  rw [reader_occupied]
  cases b <;> decide

/-- Every source store row remains fresh after the actual reader prefix. The
finite check sees only the parity, read bit, write bit, and path coordinates. -/
theorem store_fresh_reader (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeStorePiece p s b,
      m.1 ∉ occupiedAfter (readerInitial b) (readerPiece p s b) := by
  intro m hm
  have hpos : m.1 ∈ nativeStorePositions p b (output s b).1 := by
    rw [← nativeStore_positions]
    exact List.mem_map_of_mem hm
  have hstatic : ∀ (p : Parity) (b w : Bool),
      (nativeStorePositions p b w).all (fun q => decide (q ∉ readerOccupied b)) = true := by
    intro q r w
    cases q <;> cases r <;> cases w <;> decide
  rw [reader_occupied]
  have h := List.all_eq_true.mp (hstatic p b (output s b).1) m.1 hpos
  simpa only [decide_eq_true_eq] using h

theorem store_cons (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (pos 0 (sourceStartY b) 0,startTile p s b) :: storeTail p s b := by
  cases p <;> simp [storeTail,nativeStore_decomposition,startMoves]

/-- Actual reader and native-store pieces compose at the source start tile.
The only finite check is their coordinate separation. -/
theorem reader_nativeStore_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b) := by
  let sentinel : PhysicalMove 3 Label :=
    (pos 0 (sourceStartY b) 0,startTile p s b)
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ [sentinel]) := by
    exact reader_store_route S hstock hpos p s b
  have hstore := nativeStorePiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 1 (sourceStartY b) 0} (readerOccupied b)
    (nativeStorePiece p s b) hstore (by
      intro m hm
      simpa only [reader_occupied] using store_fresh_reader p s b m hm)
  have hsub : {pos 1 (sourceStartY b) 0} ⊆ readerOccupied b := by
    simpa only [Finset.singleton_subset_iff] using
      ((reader_occupied p s b).symm ▸ store_back_reader p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [store_cons p s b] at hext
  have hpost : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b) (readerPiece p s b))
      (sentinel :: storeTail p s b) := by
    simpa only [reader_occupied,sentinel] using hext
  have h := route_splice S (canonicalIndex S.tileSet)
    (readerInitial b) (readerPiece p s b) sentinel (storeTail p s b)
    hpre hpost
  rw [store_cons p s b]
  exact h

end Tile.Construction.Passes.Fan.StationCompose



end

-- source: Tile.Construction.Passes.Fan.StoreExcursionCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StoreRoute

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem terminal_split (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b = (terminalMoves p s b).dropLast ++ [storeLast p s b] := by
  rw [terminal_decomposition]
  cases p <;> rfl

/-- The source's final patched DST occurs once, at the end of the native store. -/
theorem nativeStore_split (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (nativeStorePiece p s b).dropLast ++ [storeLast p s b] := by
  let pre := startMoves p s b ++
    (List.finRange (northRunCount b (output s b).1)).map
      (Tile.Construction.Passes.Fan.NorthRunReceivers.nativeRunMove p s b) ++
    storeBridge p s b :: (terminalMoves p s b).dropLast
  have hshape : nativeStorePiece p s b = pre ++ [storeLast p s b] := by
    rw [nativeStore_decomposition,terminal_split]
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape]
  simp

end Tile.Construction.Passes.Fan.StoreExcursionCompose



end

-- source: Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StationCompose

open Tile.Construction.Passes.Fan.StoreExcursionCompose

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

theorem back_in_store_prefix (p : Parity) (s : State) (b : Bool) :
    pos 2 (storedY (output s b).1) 1 ∈
      ((nativeStorePiece p s b).dropLast.map Prod.fst) := by
  rw [List.map_dropLast,Tile.Construction.Passes.Fan.Positions.nativeStore_positions]
  have h : ∀ (q : Parity) (c v : Bool),
      pos 2 (storedY v) 1 ∈
        (Tile.Construction.Passes.Fan.Positions.nativeStorePositions q c v).dropLast := by
    intro q c v
    cases q <;> cases c <;> cases v <;> decide
  exact h p b (output s b).1

theorem entrance_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    (entryMove p s b).1 ∉ occupiedAfter (readerInitial b)
      (readerPiece p s b ++ (nativeStorePiece p s b).dropLast) := by
  rw [mem_occupiedAfter_iff,List.map_append]
  intro h
  rcases h with h | h
  · simp only [readerInitial,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with he | he
    · have hz := congrArg (fun q : Position 3 => q 2) he
      simp [entryMove,pos] at hz
    · have hz := congrArg (fun q : Position 3 => q 2) he
      cases b <;> simp [entryMove,pos] at hz
  · rcases List.mem_append.mp h with h | h
    · have hp : (readerPiece p s b).map Prod.fst =
          Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
      rw [hp] at h
      have hs : ∀ (c v : Bool),
          pos 2 (storedY v) (-1) ∉ Tile.Construction.Passes.Fan.Positions.readerPositions c := by
        intro c v
        cases c <;> cases v <;> decide
      exact hs b (output s b).1 h
    · rw [List.map_dropLast,Tile.Construction.Passes.Fan.Positions.nativeStore_positions] at h
      have hs : ∀ (q : Parity) (c v : Bool),
          pos 2 (storedY v) (-1) ∉
            (Tile.Construction.Passes.Fan.Positions.nativeStorePositions q c v).dropLast := by
        intro q c v
        cases q <;> cases c <;> cases v <;> decide
      exact hs p b (output s b).1 h

theorem back_occupied_prefix (p : Parity) (s : State) (b : Bool) :
    pos 2 (storedY (output s b).1) 1 ∈ occupiedAfter (readerInitial b)
      (readerPiece p s b ++ (nativeStorePiece p s b).dropLast) := by
  rw [mem_occupiedAfter_iff,List.map_append]
  right
  apply List.mem_append_right
  exact back_in_store_prefix p s b

/-- Exact occupied-prefix check for the patched DST to excursion entrance. -/
theorem reader_store_excursion_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b)
        (readerPiece p s b ++ (nativeStorePiece p s b).dropLast))
      ⟨storeLast p s b,zm,entryMove p s b⟩ := by
  exact entry_localStep S hstock hpos p s b _
    (entrance_fresh_prefix p s b) (back_occupied_prefix p s b)

/-- The actual reader, native store, and first excursion vertex share one
patched-DST sentinel in source order. -/
theorem reader_store_entry_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ [entryMove p s b]) := by
  let pre := readerPiece p s b ++ (nativeStorePiece p s b).dropLast
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (pre ++ [storeLast p s b]) := by
    have hh := reader_nativeStore_route S hstock hpos p s b
    rw [nativeStore_split] at hh
    simpa only [pre,List.append_assoc] using hh
  have hpost : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b) pre)
      [storeLast p s b,entryMove p s b] := by
    exact ⟨⟨zm,reader_store_excursion_localStep S hstock hpos p s b⟩,trivial⟩
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    pre (storeLast p s b) [entryMove p s b] hpre hpost
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ [entryMove p s b] =
      pre ++ storeLast p s b :: [entryMove p s b] := by
    rw [nativeStore_split]
    simp only [pre,List.append_assoc,List.singleton_append]
  rw [hshape]
  exact h

end Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.StructuralReader in
open Tile.Construction.Passes.Fan.ReaderJoint in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.ExcursionEntrance in
open Tile.Construction.Passes.Fan.RouteComposition in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ [entryMove p s b]) :=
  @Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose.reader_store_entry_route_proof
end
