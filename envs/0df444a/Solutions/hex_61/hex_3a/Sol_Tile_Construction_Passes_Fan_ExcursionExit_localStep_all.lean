-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ExcursionExit.localStep_all
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:05:28.728795+00:00
-- url     : https://prove2.me/submissions/9126b59b-8983-40f5-b16a-440ccd5cf829

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Theorems.hex_a0.hex_ab.Thm_Tile_Construction_Passes_Fan_ExcursionReceivers_adjacent_opposite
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

/-- The source polyline never immediately reverses at a vertex. This
quantifies over only its eight output-coordinate configurations. -/
theorem no_reverse (w : Output) (i : Fin (excursionPoints w).length) :
    toward (excursionPoint w i) (predecessor w i) ≠
      toward (excursionPoint w i) (successor w i) := by
  decide +revert

theorem incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i (toward (excursionPoint (output s b) i)
      (predecessor (output s b) i)) = some (.excursion p s b (incoming i)) := by
  simp [excursionTile]

theorem outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i (toward (excursionPoint (output s b) i)
      (successor (output s b) i)) = some (.excursion p s b (outgoing (output s b) i)) := by
  simp [excursionTile,Ne.symm (no_reverse (output s b) i)]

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

/-- A receiver of an internal edge is the next source index; the producer
cannot receive its own label across the opposite face. -/
theorem receiver_index (p : Parity) (s : State) (b : Bool)
    (i j : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length)
    (hf : excursionTile p s b j
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite =
      some (.excursion p s b (outgoing (output s b) i))) : j.val = i.val + 1 := by
  let w := output s b
  let d := toward (excursionPoint w i) (successor w i)
  change excursionTile p s b j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (excursionPoint w j) (predecessor w j)
  · rw [hin,incoming_face] at hf
    have h := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hc := congrArg (portCode (excursionPoints w).length) h
    simpa only [w,portCode_incoming,portCode_outgoing] using hc
  · by_cases hout : d.opposite = toward (excursionPoint w j) (successor w j)
    · rw [hout,outgoing_face] at hf
      have h := (Label.excursion.inj (Option.some.inj hf)).2.2.2
      have hc := congrArg (portCode (excursionPoints w).length) h
      have hj : j = i := by
        apply Fin.ext
        simp only [w,portCode_outgoing] at hc
        omega
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · dsimp [w] at hin hout
      simp [excursionTile,hin,hout] at hf

/-- Matching source indices give the next tile's receiving face. -/
theorem successor_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length) :
    excursionTile p s b ⟨i.val + 1,hi⟩
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite =
      some (.excursion p s b (outgoing (output s b) i)) := by
  rw [adjacent_opposite _ _ hi,incoming_face]
  simp [incoming,outgoing,hi]

end Tile.Construction.Passes.Fan.ExcursionReceivers



end

-- source: Tile.Construction.Passes.Fan.ExcursionExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noExcEdge_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit k, g₁ ≠ .excursion q st bit (.edge k))
        (h₂ : ∀ q st bit k, g₂ ≠ .excursion q st bit (.edge k)) :
    NoExcEdge (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit k
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit k (Option.some.inj h)
  · exact fun h => h₂ q st bit k (Option.some.inj h)
  · simp

theorem noExcEdge_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExcEdge (readerTile p s b r) := by
  intro e q st bit k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExcEdge_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExcEdge x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExcEdge_readerTile p s b r

theorem noExcEdge_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExcEdge (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExcEdge_tile2
  · intro q st bit k; simp
  · intro q st bit k; simp

theorem noExcEdge_startTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (startTile p s b) := by
  cases p <;> exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (startSecondTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (bridgeStartTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (northCornerTile p s b) := by
  exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExcEdge (northRunTile p s b i) := by
  exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExcEdge x.2 := by
  cases p
  · simp [rawStorePiece, noExcEdge_startTile, noExcEdge_bridgeStartTile,
      noExcEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEdge_northRunTile false s b i
    · exact noExcEdge_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExcEdge_startTile, noExcEdge_startSecondTile,
      noExcEdge_bridgeStartTile, noExcEdge_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExcEdge_northRunTile true s b i
    · exact noExcEdge_oddTerminal true s b (a, t) h

theorem noExcEdge_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEdge (returnTile p s b i) := by
  intro e q st bit k
  simp only [returnTile]
  split_ifs <;> simp

theorem noExcEdge_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEdge t) :
    NoExcEdge (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion internal-edge label on every face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExcEdge_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExcEdge t := noExcEdge_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEdge_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExcEdge_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExcEdge_changedStoreTile p s b q t ht

theorem noExcEdge_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoExcEdge (changedReturnTile p s b i) := by
  intro e q st bit k
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noExcEdge_returnTile p s b i e q st bit k

theorem noExcEdge_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExcEdge t) :
    NoExcEdge (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k

theorem noExcEdge_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExcEdge_north_tile2 _ _ _ _

theorem noExcEdge_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExcEdge_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the excursion internal-edge label on every face. -/
theorem noExcEdge_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExcEdge_changedReturnTile p s b i
    · exact noExcEdge_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExcEdge_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude excursion internal-edge on every face. -/
theorem noExcEdge_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoExcEdge x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noExcEdge_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoExcEdge t := by
      cases p
      · exact noExcEdge_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noExcEdge_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noExcEdge_changedLoTile p s b q t ht

theorem noExcEdge_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExcEdge (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExcEdge (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExcEdge (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit (.edge k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit (.edge k))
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
              none i (.excursion q st bit (.edge k)) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.excursion q st bit (.edge k)) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExcEdge (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExcEdge x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.ExcursionExclusion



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

/-- A station tile receiving a private excursion edge is its next source tile. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite =
      some (.excursion p s b (outgoing (output s b) i))) :
    t = excursionTile p s b ⟨i.val + 1,hi⟩ := by
  let e := (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite
  have hf' : t e = some (.excursion p s b (.edge i.val)) := by
    simpa [e,outgoing,hi] using hf
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | hexc
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noExcEdge_readerPiece q u c (x,t) hreader e p s b i.val hf')
          · exact False.elim (noExcEdge_nativeStorePiece q u c (x,t) hstore e p s b i.val hf')
        · obtain ⟨j,_,he⟩ := List.mem_map.mp hexc
          have ht := congrArg Prod.snd he
          change excursionTile q u c j = t at ht
          rw [← ht] at hf ⊢
          obtain ⟨hq,hu,hc⟩ := receiver_label q p u s c b j _ _ hf
          subst q
          subst u
          subst c
          have hj : j = ⟨i.val + 1,hi⟩ := Fin.ext (receiver_index p s b i j hi hf)
          subst j
          rfl
      · exact False.elim (noExcEdge_nativeReturnPiece q u c (x,t) hr e p s b i.val hf')
    · exact False.elim (guide_noExcEdge q (nextState u c) (x,t) hg e p s b i.val hf')
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf'
    exact False.elim (noExcEdge_forkTile q u c e p s b i.val hf')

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

/-- Exact station fibre, with no enumeration of control states or stocks. -/
theorem station_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length) :
    stationFamily.fibre
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite
      (some (.excursion p s b (outgoing (output s b) i))) =
      {excursionTile p s b ⟨i.val + 1,hi⟩} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_receiver p s b i hi t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨excursion_mem_station p s b _,successor_face p s b i hi⟩

/-- The release and BF launcher families contain no internal excursion edge. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (hi : i.val + 1 < (excursionPoints (output s b)).length) :
    canonicalFanFamily.fibre
      (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite
      (some (.excursion p s b (outgoing (output s b) i))) =
      {excursionTile p s b ⟨i.val + 1,hi⟩} := by
  let e := (toward (excursionPoint (output s b) i) (successor (output s b) i)).opposite
  let g : Option Label := some (.excursion p s b (outgoing (output s b) i))
  have hr : routeRoleFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    apply roleTile_noExcEdge q r e p s b i.val
    simpa [g,outgoing,hi] using hf
  have hb : bfLauncherFamily.fibre e g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    change bfLauncherTile q e = some (.excursion p s b (outgoing (output s b) i)) at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre e g ∪ routeRoleFamily.fibre e g) ∪
    bfLauncherFamily.fibre e g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_fibre p s b i hi

end Tile.Construction.Passes.Fan.ExcursionJoint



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

theorem noExit_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q st bit, g₁ ≠ .excursion q st bit .exit) (h₂ : ∀ q st bit,
        g₂ ≠ .excursion q st bit .exit) :
    NoExit (tile2 d₁ g₁ d₂ g₂) := by
  intro e q st bit
  simp only [tile2]
  split_ifs
  · exact fun h => h₁ q st bit (Option.some.inj h)
  · exact fun h => h₂ q st bit (Option.some.inj h)
  · simp

theorem noExit_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoExit (readerTile p s b r) := by
  intro e q st bit
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noExit_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoExit x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noExit_readerTile p s b r

theorem noExit_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoExit (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noExit_tile2
  · intro q st bit; simp
  · intro q st bit; simp

theorem noExit_startTile (p : Parity) (s : State) (b : Bool) :
    NoExit (startTile p s b) := by
  cases p <;> exact noExit_north_tile2 _ _ _ _

theorem noExit_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoExit (startSecondTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

theorem noExit_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoExit (bridgeStartTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

theorem noExit_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoExit (northCornerTile p s b) := by
  exact noExit_north_tile2 _ _ _ _

theorem noExit_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoExit (northRunTile p s b i) := by
  exact noExit_north_tile2 _ _ _ _

theorem noExit_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoExit x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

theorem noExit_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoExit x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

theorem noExit_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoExit x.2 := by
  cases p
  · simp [rawStorePiece, noExit_startTile, noExit_bridgeStartTile,
      noExit_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExit_northRunTile false s b i
    · exact noExit_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noExit_startTile, noExit_startSecondTile,
      noExit_bridgeStartTile, noExit_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExit_northRunTile true s b i
    · exact noExit_oddTerminal true s b (a, t) h

theorem noExit_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoExit (returnTile p s b i) := by
  intro e q st bit
  simp only [returnTile]
  split_ifs <;> simp

theorem noExit_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExit t) :
    NoExit (changedStoreTile p s b q t) := by
  intro e r st bit
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the excursion exit label on every face. This
feeds the station part of the joint excursion receiver classification. -/
theorem noExit_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoExit x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExit t := noExit_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExit_north_tile2 _ _ _ _
    · simpa only [hbridge] using noExit_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExit_changedStoreTile p s b q t ht

theorem noExit_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoExit t) :
    NoExit (changedLoTile p s b q t) := by
  intro e r st bit
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit

theorem noExit_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoExit x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noExit_north_tile2 _ _ _ _

theorem noExit_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoExit x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noExit_north_tile2 _ _ _ _

theorem noExit_forkTile (p : Parity) (s : State) (b : Bool) :
    NoExit (forkTile p s b) := by
  intro e q st bit
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noExit (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoExit (roleTile p r) := by
  intro e q st bit
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.excursion q st bit .exit)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .exit)
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.excursion q st bit .exit)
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
              none i (.excursion q st bit .exit) (by simp)
              (by intro j; simp) (by intro d l h; cases h) e
      · exact serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
          (.route p .upperStart) (fun j => .route p (.headEdge j))
          none i (.excursion q st bit .exit) (by simp)
          (by intro j; simp) (by intro d l h; cases h) e
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noExit (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoExit x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit
  simp only [guideTile]
  split_ifs <;> simp

/-- The exit label occurs in a patched return tile precisely at its entry.
The label itself recovers the entire parity/control/read key. -/
theorem changedReturn_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length)
    (hf : changedReturnTile q u c j zm = some (.excursion p s b .exit)) :
    changedReturnTile q u c j = changedReturnTile p s b (firstReturnIndex p s b) := by
  by_cases hz : j.val = 0
  · have hf' : some (Label.excursion q u c .exit) = some (.excursion p s b .exit) := by
      simpa [changedReturnTile,hz,zm,xm] using hf
    obtain ⟨hq,hu,hc,_⟩ := Label.excursion.inj (Option.some.inj hf')
    subst q
    subst u
    subst c
    have hj : j = firstReturnIndex p s b := Fin.ext hz
    subst j
    rfl
  · apply False.elim
    apply noExit_returnTile q u c j zm p s b
    simpa [changedReturnTile,hz,zm,xm,ym,yp] using hf

/-- Return bridges use north ports, so a return-path receiver comes from
one of its source-indexed patched vertices. -/
theorem returnPath_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeReturnPath q u c)
    (hf : x.2 zm = some (.excursion p s b .exit)) :
    x.2 = changedReturnTile p s b (firstReturnIndex p s b) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown q (output u c).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact changedReturn_exit_receiver p q s u b c j hf
    · have hn : NoExit (returnBridge q u c).2 := by
        apply noExit_north_tile2
      exact False.elim (hn zm p s b hf)
  · simp [hc] at hj
    subst x
    exact changedReturn_exit_receiver p q s u b c j hf

/-- The LO tail carries only north/guide ports, so it cannot add a second
excursion exit receiver. -/
theorem returnPiece_exit_receiver (p q : Parity) (s u : State) (b c : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeReturnPiece q u c)
    (hf : x.2 zm = some (.excursion p s b .exit)) :
    x.2 = changedReturnTile p s b (firstReturnIndex p s b) := by
  rcases List.mem_append.mp hx with hp | ht
  · exact returnPath_exit_receiver p q s u b c x hp hf
  · obtain ⟨⟨a,t⟩,ha,rfl⟩ := List.mem_map.mp ht
    have hn : NoExit t := by
      cases q
      · exact noExit_evenLoTail false u c (a,t) (by simpa using ha)
      · exact noExit_oddLoTail true u c (a,t) (by simpa using ha)
    exact False.elim (noExit_changedLoTile q u c a t hn zm p s b hf)

/-- The last excursion edge rises into the native return entry. -/
theorem last_up (w : Output) (i : Fin (excursionPoints w).length)
    (hlast : i.val + 1 = (excursionPoints w).length) :
    toward (excursionPoint w i) (Tile.Construction.Passes.Fan.StructuralExcursion.successor w i) =
        zp := by
  decide +revert

/-- An excursion tile cannot receive an exit on its downward face: only
its last outgoing face owns that port, and that face points upward. -/
theorem excursion_noExitZm (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    excursionTile p s b i zm ≠ some (.excursion q u c .exit) := by
  intro hf
  simp only [excursionTile] at hf
  split_ifs at hf with hin hout
  · have hg := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    simp only [Tile.Construction.Passes.Fan.StructuralExcursion.incoming] at hg
    split_ifs at hg <;> contradiction
  · have hg := (Label.excursion.inj (Option.some.inj hf)).2.2.2
    have hlast : i.val + 1 = (excursionPoints (output s b)).length := by
      by_cases hn : i.val + 1 < (excursionPoints (output s b)).length
      · simp [Tile.Construction.Passes.Fan.StructuralExcursion.outgoing,hn] at hg
      · omega
    rw [last_up _ _ hlast] at hout
    simp [zm,zp] at hout

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The sole station exit receiver is the first native return tile. -/
theorem station_exit_receiver (p : Parity) (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.excursion p s b .exit)) :
    t = changedReturnTile p s b (firstReturnIndex p s b) := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | hexc
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noExit_readerPiece q u c (x,t) hreader zm p s b hf)
          · exact False.elim (noExit_nativeStorePiece q u c (x,t) hstore zm p s b hf)
        · obtain ⟨j,_,he⟩ := List.mem_map.mp hexc
          have ht := congrArg Prod.snd he
          change excursionTile q u c j = t at ht
          rw [← ht] at hf
          exact False.elim (excursion_noExitZm q p u s c b j hf)
      · exact returnPiece_exit_receiver p q s u b c (x,t) hr hf
    · exact False.elim (guide_noExit q (nextState u c) (x,t) hg zm p s b hf)
  · have he : t = forkTile q u c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noExit_forkTile q u c zm p s b hf)

/-- The source entry is present even when a later return vertex inserts a bridge. -/
theorem firstReturn_mem_station (p : Parity) (s : State) (b : Bool) :
    changedReturnTile p s b (firstReturnIndex p s b) ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  let i := firstReturnIndex p s b
  let a := returnPoint p (output s b).1 i
  refine ⟨p,s,b,northShift (sourceStoreY (output s b).1) (pos a.1 a.2.1 a.2.2),?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  split_ifs <;> simp [a,i]

theorem firstReturn_face (p : Parity) (s : State) (b : Bool) :
    changedReturnTile p s b (firstReturnIndex p s b) zm = some (.excursion p s b .exit) := by
  simp [changedReturnTile,firstReturnIndex,zm,xm]

/-- Exact station-level exit handoff fibre. -/
theorem station_exit_fibre (p : Parity) (s : State) (b : Bool) :
    stationFamily.fibre zm (some (.excursion p s b .exit)) =
      {changedReturnTile p s b (firstReturnIndex p s b)} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_exit_receiver p s b t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨firstReturn_mem_station p s b,firstReturn_face p s b⟩

/-- No release or BF launcher role adds an excursion-exit receiver. -/
theorem canonical_exit_fibre (p : Parity) (s : State) (b : Bool) :
    canonicalFanFamily.fibre zm (some (.excursion p s b .exit)) =
      {changedReturnTile p s b (firstReturnIndex p s b)} := by
  let g : Option Label := some (.excursion p s b .exit)
  have hr : routeRoleFamily.fibre zm g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noExit q r zm p s b hf
  have hb : bfLauncherFamily.fibre zm g = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,g,zm] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  change (stationFamily.fibre zm g ∪ routeRoleFamily.fibre zm g) ∪
    bfLauncherFamily.fibre zm g = _
  rw [hr,hb]
  simp only [Finset.union_empty]
  exact station_exit_fibre p s b

open Tile.ATAM

open Tile.Construction.Passes.Fan.ExcursionReceivers

/-- Every excursion outgoing face, including its exit sentinel, has the
specified unique receiver in the FAN-local canonical union. -/
theorem outgoing_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    canonicalFanFamily.fibre
      (toward (excursionPoint (output s b) i)
        (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)).opposite
      (some (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing
          (output s b) i))) =
      {nextTile p s b i} := by
  by_cases hi : i.val + 1 < (excursionPoints (output s b)).length
  · simpa [nextTile,hi] using Tile.Construction.Passes.Fan.ExcursionJoint.canonical_fibre p s b i hi
  · have hl : i.val + 1 = (excursionPoints (output s b)).length := by omega
    rw [last_up _ _ hl]
    simpa [nextTile,hi,Tile.Construction.Passes.Fan.StructuralExcursion.outgoing,
      zp,zm,Direction.opposite,AxisSign.opposite] using canonical_exit_fibre p s b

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

/-- A local excursion step includes the final native-return handoff. The
only non-route glue faces its placed predecessor. -/
theorem localStep_all_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)) ∉ occupied)
    (hprev : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,excursionTile p s b i),
        toward (excursionPoint (output s b) i)
            (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i),
        (nbr q (toward (excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)),
              nextTile p s b i)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · exact indexedIncoming_of_fibre S hstock hpos _ _ _ _
      (outgoing_face p s b i) (outgoing_fibre p s b i)
  · intro e he
    by_cases hp : e = toward (excursionPoint (output s b) i)
        (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [excursionTile,hp,he])

end Tile.Construction.Passes.Fan.ExcursionExit



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ExcursionExit in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralReader in
open Tile.Construction.Passes.Fan.StructuralGuide in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.StructuralReturn in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.Route in
open Tile.Construction.Passes.Fan.StructuralRouteRoles in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
open Tile.ATAM in
open Tile.Construction.Passes.Fan.ExcursionReceivers in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)) ∉ occupied)
    (hprev : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)) ∈ occupied),
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,excursionTile p s b i),
        toward (excursionPoint (output s b) i)
            (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i),
        (nbr q (toward (excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)),
              nextTile p s b i)⟩ :=
  @Tile.Construction.Passes.Fan.ExcursionExit.localStep_all_proof
end
