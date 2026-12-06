-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.Links.fan_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:50:50.389182+00:00
-- url     : https://prove2.me/submissions/475f08cf-368c-4604-bfd6-818f307c0d82

import Definitions.hex_07.hex_37.Def_Tile_Construction_Passes_Fan_ReleaseForkBranch
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_b6.hex_03.Def_Tile_Construction_Passes_Fan_ForkExit
import Definitions.hex_ed.hex_8e.Def_Tile_Construction_Passes_Fan_RouteOK
import Theorems.hex_81.hex_fd.Thm_Tile_Construction_Passes_Fan_GuideCompose_stationPiece_route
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
import Mathlib.Tactic.DeriveFintype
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
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.IntervalCases
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs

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

open Tile.Checker.FiniteSeed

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

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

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

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem west_edge (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30) :
    westTile p i xm = westTile p ⟨i.val + 1, hi⟩ xp := by
  simp [westTile, westIncoming, westOutgoing, hi, xp, xm]

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralStateCode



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

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

/-- An axis segment commutes with horizontal translation: its step count and
orientation depend only on coordinate differences. -/
theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    axisSegment (shiftX d a) (shiftX d b) =
      (axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [axisSegment, shiftX, hx, bne_iff_ne]
  split_ifs <;> simp [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]
  all_goals
    intro i hi horder
    omega

/-- Translating the corner list translates the entire source polyline. The
proof follows the list recursion, independently of path length. -/
theorem polyline_shiftX (d : Int) (xs : List Pt) :
    polyline (xs.map (shiftX d)) = (polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, polyline, axisSegment_shiftX,
        List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

/-- The source direction selector depends on coordinate differences, so a
common horizontal translation preserves even its fallback direction. -/
theorem toward_shiftX (d : Int) (a b : Pt) :
    toward (shiftX d a) (shiftX d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, shiftX, hp, hm]
  rfl

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners first (x + d) = (lowerCorners first x).map (shiftX d) := by
  cases first <;> simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints first (x + d) = (lowerPoints first x).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem tailPoints_shiftX (x d : Int) :
    tailPoints (x + d) = (tailPoints x).map (shiftX d) := by
  have hc : [(x + d,2,0), (x + d,2,5), (x + d + 1,2,5),
      (x + d + 1,8,5), (x + d,8,5)] =
      ([(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] : List Pt).map
        (shiftX d) := by simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  rw [hc, polyline_shiftX, List.map_dropLast]

/-- A translated path has the same row at each semantic path index. -/
theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints first x).length = (lowerPoints first 31).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

theorem tailPoints_length (x : Int) :
    (tailPoints x).length = (tailPoints 31).length := by
  have h := congrArg List.length (tailPoints_shiftX 31 (x - 31))
  simpa using h

/-- A lower-path row is independent of the release column. -/
theorem lowerTile_eq (p : Parity) (first : Bool) (x : Int)
    (i : Fin (lowerPoints first x).length) :
    serialTile (lowerPoints first x) (x,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i =
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance))
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (lowerPoints first 31) (31,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem tailTile_eq (p : Parity) (x : Int)
    (i : Fin (tailPoints x).length) :
    serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i =
    serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
      ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩ := by
  have hp := tailPoints_shiftX 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (tailPoints 31) (31,1,0)
    (.resetStart p .live) (fun k => .route p (.tailEdge k))
    (some (xm, .route p .tailFork))
    ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

theorem role_mem (p : Parity) (r : Role) :
    roleTile p r ∈ routeRoleFamily.stock :=
  Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,r)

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

theorem serialTile_edge_index (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (k : Nat) (e : Direction 3)
    (hin : incoming ≠ edge k) (hedge : Function.Injective edge)
    (hfinal : ∀ d g, finalPort = some (d,g) → g ≠ edge k)
    (hface : serialTile xs producer incoming edge finalPort i e = some (edge k)) :
    i.val = k + 1 ∨ i.val = k := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hz : i.val = 0
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      exact False.elim (hin (Option.some.inj hface))
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      have hk := hedge (Option.some.inj hface)
      left
      omega
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        exact Or.inr (hedge (Option.some.inj hface))
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        contradiction
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      cases hf : finalPort with
      | none => simp only [↓reduceIte, dite_false, dite_true, hf] at hface; contradiction
      | some dg =>
        obtain ⟨d,g⟩ := dg
        simp only [↓reduceIte, dite_false, dite_true, hf] at hface
        by_cases hd : e = d
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          exact False.elim (hfinal d g hf (Option.some.inj hface))
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          contradiction

/-- A serial row cannot receive its own outgoing edge from the opposite
direction. This uses the edge grammar and direction involution only. -/
theorem serialTile_no_own_edge (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length) (hin : incoming ≠ edge i.val)
    (hedge : Function.Injective edge) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite ≠
      some (edge i.val) := by
  intro hface
  let d := toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
  by_cases he : d.opposite = toward (point xs i) (prior xs producer i)
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      apply hin
      simpa only [hz] using Option.some.inj hface
    · simp only [hz, ↓reduceIte] at hface
      have h := hedge (Option.some.inj hface)
      omega
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, hn, ↓reduceIte] at hface
    have hd : d.opposite ≠ d := Direction.opposite_ne_self d
    change (if d.opposite = d then some (edge i.val) else none) = _ at hface
    simp only [hd, ↓reduceIte] at hface
    contradiction

theorem serial_next_receiver (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length)
    (hreverse : toward (point xs ⟨i.val + 1,hn⟩) (point xs i) =
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite) :
    serialTile xs producer incoming edge finalPort ⟨i.val + 1,hn⟩
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite =
        some (edge i.val) := by
  have hz : i.val + 1 ≠ 0 := by omega
  simp only [serialTile, prior, hz, ↓reduceIte, Nat.add_sub_cancel]
  rw [hreverse]
  simp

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

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (westIncoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [westIncoming, incomingCode, hi]
  · simp [westIncoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective westIncoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

theorem west_fibre_xp (p : Parity) (i : Fin 30) :
    westFamily.fibre xp (some (.west p (westIncoming i))) =
      {westTile p i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hface⟩
    obtain ⟨⟨q,j⟩, hj⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change westTile q j = t at hj
    rw [← hj] at hface ⊢
    have hlabel : Label.west q (westIncoming j) = .west p (westIncoming i) := by
      simpa [westTile] using hface
    have hp : q = p := (Label.west.inj hlabel).1
    have hi : j = i := incoming_injective (Label.west.inj hlabel).2
    subst q; subst j
    simp
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock westFamily (p,i), by simp [westTile]⟩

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

theorem noWest_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .west q w) (h₂ : ∀ q w, g₂ ≠ .west q w) :
    NoWest (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noWest_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoWest (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noWest_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoWest (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noWest_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoWest (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noWest_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoWest x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noWest_readerTile p s b r

theorem noWest_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_guideTile p s i

theorem noWest_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoWest x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noWest_excursionTile p s b i

theorem noWest_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoWest (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noWest_tile2
  · intro q w; simp
  · intro q w; simp

theorem noWest_startTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startTile p s b) := by
  cases p <;> exact noWest_north_tile2 _ _ _ _

theorem noWest_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoWest (startSecondTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoWest (bridgeStartTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoWest (northCornerTile p s b) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoWest (northRunTile p s b i) := by
  exact noWest_north_tile2 _ _ _ _

theorem noWest_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoWest x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoWest x.2 := by
  cases p
  · simp [rawStorePiece, noWest_startTile, noWest_bridgeStartTile,
      noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile false s b i
    · exact noWest_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noWest_startTile, noWest_startSecondTile,
      noWest_bridgeStartTile, noWest_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noWest_northRunTile true s b i
    · exact noWest_oddTerminal true s b (a, t) h

theorem noWest_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noWest_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noWest_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoWest t := noWest_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_north_tile2 _ _ _ _
    · simpa only [hbridge] using noWest_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noWest_changedStoreTile p s b q t ht

theorem noWest_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoWest (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noWest_returnTile p s b i e q w

theorem noWest_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoWest t) :
    NoWest (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noWest_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noWest_north_tile2 _ _ _ _

theorem noWest_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoWest x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noWest_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noWest_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noWest_changedReturnTile p s b i
    · exact noWest_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noWest_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noWest_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoWest x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noWest_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoWest t := by
      cases p
      · exact noWest_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noWest_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noWest_changedLoTile p s b q t ht

theorem noWest_forkTile (p : Parity) (s : State) (b : Bool) :
    NoWest (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noWest_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoWest x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noWest_readerPiece p s b x hreader
  · exact noWest_nativeStorePiece p s b x hstore
  · exact noWest_excursionPiece p s b x hexcursion
  · exact noWest_nativeReturnPiece p s b x hreturn

theorem noWest_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoWest x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noWest_nativeStationPiece p s b x hnative
  · exact noWest_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noWest_forkTile p s b

theorem stationFamily_noWest (e : Direction 3) (q : Parity) (w : WestPort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.west q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noWest_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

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

end Tile.Construction.Passes.Fan.StructuralGuideEdgeExclusion

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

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

theorem incoming_ne_arrive (i : Fin 30) : westIncoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (westIncoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west (q p : Parity) (i : Fin 30) (r : Role)
    (hface : roleTile q r xp = some (.west p (westIncoming i))) :
    ∃ j : Fin 30, r = .west j := by
  cases r with
  | west j => exact ⟨j,rfl⟩
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p (westIncoming i))
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p (westIncoming i)) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork =>
    have hbad := incoming_ne_arrive i
    simp [roleTile, middleForkTile, xp, xm, zm, zp] at hface
    exact False.elim (hbad hface.2.symm)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p (westIncoming i)) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

/-- The final west edge enters the actual middle fork; no other route role
receives its arrival port on the east face. -/
theorem role_receiver_arrive (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.west p .arrive)) :
    r = .middleFork := by
  cases r with
  | west j =>
    have hb := incoming_ne_arrive j
    have hh : westIncoming j = .arrive := by
      have hh' : Label.west q (westIncoming j) = .west p .arrive := by
        simpa [roleTile,westTile] using hface
      exact (Label.west.inj hh').2
    exact False.elim (hb hh)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm, .route q .tailFork)) j (.west p .arrive)
      (by simp) (by intro k; simp) (by intro d l hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_face (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_face (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.west p .arrive) xp
      (by simp) (by intro k; simp)
      (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | middleFork => rfl
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.west p .arrive) (by simp) (by intro k; simp)
      (by intro d l hf; cases hf) xp
    simp only [roleTile, headTile] at hface
    simp only [show xp ≠ zp by simp [xp,zp], ↓reduceIte] at hface
    exact False.elim (h hface)
  | gate bay => simp [roleTile, gateTile, xp, zp, zm] at hface

theorem routeRoleFamily_west_fibre (p : Parity) (i : Fin 30) :
    routeRoleFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨j,rfl⟩ := role_receiver_west q p i r hface
    have hm : westTile q j ∈ westFamily.fibre xp (some (.west p (westIncoming i))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨Tile.Construction.Family.Family.gen_mem_stock
          westFamily (q,j),hface⟩
    rw [west_fibre_xp] at hm
    exact hm
  · intro ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,.west i), by
        simp [westTile]⟩

/-- Native station and BF launcher faces do not receive west ports. -/
theorem canonical_west_port_fibre (p : Parity) (w : WestPort) :
    canonicalFanFamily.fibre xp (some (.west p w)) = routeRoleFamily.fibre xp
        (some (.west p w)) := by
  have hs : Tile.Construction.Passes.Fan.Station.stationFamily.fibre xp
      (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    rintro ht
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp p w t ht hface
  have hb : bfLauncherFamily.fibre xp (some (.west p w)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨ht,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    simp [bfLauncherFamily, bfLauncherTile, xp, zm] at hface
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb]
  simp

theorem canonical_west_fibre (p : Parity) (i : Fin 30) :
    canonicalFanFamily.fibre xp (some (.west p (westIncoming i))) = {westTile p i} := by
  rw [canonical_west_port_fibre,routeRoleFamily_west_fibre]

/-- The final west tile hands off to the source middle fork in the joint
stock. The fork's later two-way release is handled separately. -/
theorem canonical_arrive_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.west p .arrive)) = {middleForkTile p} := by
  rw [canonical_west_port_fibre]
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at hr
    rw [← hr] at hface ⊢
    have hrole := role_receiver_arrive q p r hface
    subst r
    have hpar : q = p := by
      simpa [roleTile,middleForkTile] using hface
    subst q
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,.middleFork),
      by simp [roleTile,middleForkTile]⟩

/-- Receiver law used by the pass frontier, in a system programmed with the
same joint-local generator. Full-U4 transport is a separate fibre equality. -/
theorem mem_west_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p i) xm ↔ t = westTile p ⟨i.val + 1,hi⟩ := by
  let j : Fin 30 := ⟨i.val + 1,hi⟩
  have hu : westTile p i xm = some (.west p (westIncoming j)) := by
    rw [west_edge p i hi]
    simp [westTile,j]
  have hf := canonical_west_fibre p j
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p (westIncoming j)))) ↔ t = westTile p j
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p (westIncoming j)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p (westIncoming j))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p (westIncoming j),hface,rfl,hpos _⟩

/-- The final west phase enters the actual middle-fork role. -/
theorem mem_arrive_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (westTile p 29) xm ↔ t = middleForkTile p := by
  have hu : westTile p 29 xm = some (.west p .arrive) := by
    simp [westTile,westOutgoing,xm,xp]
  have hf := canonical_arrive_fibre p
  rw [mem_incomingTiles, hu]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .arrive))) ↔ t = middleForkTile p
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .arrive) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .arrive)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .arrive,hface,rfl,hpos _⟩

/-- The source west corridor has distinct cells, independently of its
station's horizontal translation. -/
theorem west_position_injective (x : Int) :
    Function.Injective (fun i : Fin 30 => pos (x - 2 - (i.val : Int)) 8 5) := by
  intro i j h
  have hx := congrFun h 0
  simp only [pos, Matrix.cons_val_zero] at hx
  apply Fin.ext
  omega

/-- Consecutive source roles occupy adjacent cells in the west direction. -/
theorem west_position_next (x : Int) (i : Fin 30) (hi : i.val + 1 < 30) :
    nbr (pos (x - 2 - (i.val : Int)) 8 5) xm =
      pos (x - 2 - ((i.val + 1 : Nat) : Int)) 8 5 := by
  funext a
  fin_cases a <;>
    simp [nbr,Position.translate,Direction.step,AxisSign.coefficient,xm,pos] <;>
    omega

/-- An interior west step needs only a vacant successor and its occupied
predecessor. Its receiver is derived from the joint semantic stock, and the
remaining four faces are blank. This supplies the local route obligation
without a generated port-index certificate. -/
theorem west_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val + 1 < 30)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q xm ∉ occupied) (hprev : nbr q xp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,westTile p i),xm,(nbr q xm,westTile p ⟨i.val + 1,hi⟩)⟩ := by
  refine ⟨rfl,hnext,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_west_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro e he
    by_cases hp : e = xp
    · subst e
      exact Or.inl hprev
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank (by simp [westTile,hp,he])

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

open Tile.ATAM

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

theorem guideIndex_eq (i : Nat) (hi : i < 63) : guideIndex i = ⟨i,hi⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

end Tile.Construction.Passes.Fan.RouteOK



end

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

theorem template_head (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ((fanDriver p).template s b).head? = some ((fanDriver p).first s b) := by
  rfl

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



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

open Tile.Construction.Passes.Fan.Driver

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

theorem stationPiece_positions (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      stationPositions p b (output s b) := by
  simp only [stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, excursion_positions, nativeReturn_positions]
  rfl

theorem not_mem_of_all {xs : List (Position 3)} (q : Position 3)
    (h : xs.all (fun r => decide (r ≠ q)) = true) : q ∉ xs := by
  intro hq
  have hne := List.all_eq_true.mp h q hq
  exact (of_decide_eq_true hne) rfl

theorem readerExitFree (b final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ readerPositions b := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases b <;> cases final <;> decide +kernel

theorem storeExitFree (p : Parity) (b w final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ nativeStorePositions p b w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases p <;> cases b <;> cases w <;> cases final <;> decide +kernel

theorem excursionExitFree (w : Output) (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ excursionPositions w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  rcases w with ⟨w₀, w₁, w₃⟩
  cases w₀ <;> cases w₁ <;> cases w₃ <;> cases final <;> decide +kernel

theorem returnExitFree (p : Parity) (w final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ nativeReturnPositions p w := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases p <;> cases w <;> cases final <;> decide +kernel

theorem guideExitFree (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ guidePositions ++ [pos 31 1 0] := by
  apply not_mem_of_all (q := if final then pos 31 2 0 else pos 31 1 1)
  cases final <;> decide +kernel

theorem stationPositions_exit_not_mem (p : Parity) (b : Bool) (w : Output)
    (final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉ stationPositions p b w := by
  intro h
  change (if final then pos 31 2 0 else pos 31 1 1) ∈
    readerPositions b ++ nativeStorePositions p b w.1 ++
      excursionPositions w ++ nativeReturnPositions p w.1 ++
      guidePositions ++ [pos 31 1 0] at h
  simp only [List.append_assoc] at h
  rcases List.mem_append.mp h with hr | h
  · exact readerExitFree b final hr
  rcases List.mem_append.mp h with hs | h
  · exact storeExitFree p b w.1 final hs
  rcases List.mem_append.mp h with he | h
  · exact excursionExitFree w final he
  rcases List.mem_append.mp h with ht | hg
  · exact returnExitFree p w.1 final ht
  · exact guideExitFree final hg

theorem driver_exit_not_mem (p : Parity) (s : State) (b final : Bool) :
    ((fanDriver p).exit s b final).1 ∉ (stationPiece p s b).map Prod.fst := by
  rw [stationPiece_positions]
  cases final
  · simpa [fanDriver] using stationPositions_exit_not_mem p b (output s b) false
  · simpa [fanDriver] using stationPositions_exit_not_mem p b (output s b) true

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

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Passes.Fan.ForkExit
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unreachableTactic false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.Positions

open Tile.Construction.Passes.Fan.RouteOK

theorem fork_zp_position : nbr (pos 31 1 0) zp = pos 31 1 1 := by decide

theorem fork_yp_position : nbr (pos 31 1 0) yp = pos 31 2 0 := by decide

theorem noLo3Zm_readerOther (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) (hr : r ≠ .lu) :
    NoLo3Zm (readerTile p s b r) := by
  intro q st
  cases r <;> cases b <;> simp_all [readerTile,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_startTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (startTile p s b) := by
  intro q st
  cases p <;> simp [startTile,tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (startSecondTile p s b) := by
  intro q st
  simp [startSecondTile,tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (bridgeStartTile p s b) := by
  intro q st
  simp [bridgeStartTile,tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (northCornerTile p s b) := by
  intro q st
  simp [northCornerTile,tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLo3Zm (northRunTile p s b i) := by
  intro q st
  simp [northRunTile,tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLo3Zm x.2 := by
  cases p
  · simp [rawStorePiece,noLo3Zm_startTile,noLo3Zm_bridgeStartTile,
      noLo3Zm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noLo3Zm_northRunTile false s b i
    · exact noLo3Zm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noLo3Zm_startTile,noLo3Zm_startSecondTile,
      noLo3Zm_bridgeStartTile,noLo3Zm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noLo3Zm_northRunTile true s b i
    · exact noLo3Zm_oddTerminal true s b (a,t) h

theorem noLo3Zm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoLo3Zm t) :
    NoLo3Zm (changedStoreTile p s b q t) := by
  intro r st
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st

theorem noLo3Zm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noLo3Zm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · intro r st; simp [storeBridge,tile2,zm,xm,xp,ym,yp,zp]
    · simpa only [hbridge] using noLo3Zm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noLo3Zm_changedStoreTile p s b q t ht

theorem noLo3Zm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLo3Zm (returnTile p s b i) := by
  intro q st
  simp only [returnTile]
  split_ifs <;> simp_all

theorem noLo3Zm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoLo3Zm (changedReturnTile p s b i) := by
  intro q st
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noLo3Zm_returnTile p s b i q st

theorem noLo3Zm_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro q st; simp [tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  intro q st
  simp [tile2,zm,xm,xp,ym,yp,zp]

theorem noLo3Zm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noLo3Zm_changedReturnTile p s b i
    · intro q st; simp [returnBridge,tile2,zm,xm,xp,ym,yp,zp]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noLo3Zm_changedReturnTile p s b i

theorem noLo3Zm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoLo3Zm t) :
    NoLo3Zm (changedLoTile p s b q t) := by
  intro r st
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r st

theorem noLo3Zm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoLo3Zm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noLo3Zm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoLo3Zm t := by
      cases p
      · exact noLo3Zm_evenLoTail false s b (q,t) (by simpa using hraw)
      · exact noLo3Zm_oddLoTail true s b (q,t) (by simpa using hraw)
    exact noLo3Zm_changedLoTile p s b q t ht

theorem noLo3Zm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoLo3Zm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st
  simp only [excursionTile]
  split_ifs <;> simp

theorem noLo3Zm_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoLo3Zm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st
  simp only [guideTile]
  split_ifs <;> simp

theorem noLo3Zm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLo3Zm (forkTile p s b) := by
  intro q st
  simp [forkTile,zm,xm,xp,ym,yp,zp]

theorem station_lo3_receiver (p : Parity) (s : State)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t zm = some (.north (.lo p s 3))) :
    t = readerTile p s false .lu := by
  obtain ⟨q,v,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hpair | hexc
        · rcases List.mem_append.mp hpair with hreader | hstore
          · obtain ⟨r,_,hr⟩ := List.mem_map.mp hreader
            have he : readerTile q v c r = t := congrArg Prod.snd hr
            rw [← he] at hf ⊢
            by_cases hrole : r = Tile.Construction.Passes.Fan.StructuralReader.Role.lu
            · subst r
              have hlabel : q = p ∧ v = s := by
                simpa [readerTile,zm,xp] using hf
              rcases hlabel with ⟨rfl,rfl⟩
              cases c <;> rfl
            · exact False.elim (noLo3Zm_readerOther q v c r hrole p s hf)
          · exact False.elim (noLo3Zm_nativeStorePiece q v c (x,t) hstore p s hf)
        · exact False.elim (noLo3Zm_excursionPiece q v c (x,t) hexc p s hf)
      · exact False.elim (noLo3Zm_nativeReturnPiece q v c (x,t) hreturn p s hf)
    · exact False.elim (noLo3Zm_guidePiece q (nextState v c) (x,t) hguide p s hf)
  · have he : t = forkTile q v c := congrArg Prod.snd (List.mem_singleton.mp hfork)
    rw [he] at hf
    exact False.elim (noLo3Zm_forkTile q v c p s hf)

theorem station_lo3_fibre (p : Parity) (s : State) :
    stationFamily.fibre zm (some (.north (.lo p s 3))) =
      {readerTile p s false .lu} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    exact Finset.mem_singleton.mpr (station_lo3_receiver p s t ht hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨?_,by simp [readerTile,zm,xp]⟩
    apply (mem_stationFamily_stock_iff _).mpr
    exact ⟨p,s,false,readerPos false .lu,by simp [stationPiece,nativeStationPiece,readerPiece]⟩

theorem noLo3Zm_roleTile (p : Parity) (r :
    Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoLo3Zm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.north (.lo q st 3))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) zm
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.lo q st 3)) (by simp) (by intro j; simp)
        (by intro d l h; cases h) zm
      have hne : zm ≠ zp := by decide
      simpa [roleTile,headTile,hne] using hbase
  | tailFork => simp [roleTile,tailForkTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,zm,xm,xp,ym,yp,zp] <;> split_ifs <;> simp_all

theorem canonical_nextLU_fibre (p : Parity) (s : State) :
    canonicalFanFamily.fibre zm (some (.north (.lo p s 3))) =
      {readerTile p s false .lu} := by
  have hr : routeRoleFamily.fibre zm (some (.north (.lo p s 3))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noLo3Zm_roleTile q r p s hf
  have hb : bfLauncherFamily.fibre zm (some (.north (.lo p s 3))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,zm] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hr,hb]
  simpa using station_lo3_fibre p s

theorem nextLU_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (forkTile p s b) zp ↔
      t = readerTile p (nextState s b) false .lu := by
  have hf := canonical_nextLU_fibre p (nextState s b)
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : forkTile p s b zp =
      some (.north (.lo p (nextState s b) 3)) := by rfl
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t zm = some (.north (.lo p (nextState s b) 3)) := by
      calc
        t zm = t zp.opposite := rfl
        _ = some g := hg
        _ = some (.north (.lo p (nextState s b) 3)) := he.symm
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre zm
        (some (.north (.lo p (nextState s b) 3))) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.north (.lo p (nextState s b) 3),hrecv,rfl,hpos _⟩

theorem noResetYm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ readerPiece p s b) :
    NoResetYm x.2 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  cases r <;> simp [readerTile,ym,xm,xp,yp,zm,zp]

theorem noResetYm_north_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : NorthPort) :
    NoResetYm (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  intro p key
  simp only [tile2]
  split_ifs <;> simp

theorem noResetYm_startTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (startTile p s b) := by
  cases p <;> exact noResetYm_north_tile2 _ _ _ _

theorem noResetYm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (startSecondTile p s b) := noResetYm_north_tile2 _ _ _ _

theorem noResetYm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (bridgeStartTile p s b) := noResetYm_north_tile2 _ _ _ _

theorem noResetYm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (northCornerTile p s b) := noResetYm_north_tile2 _ _ _ _

theorem noResetYm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoResetYm (northRunTile p s b i) := noResetYm_north_tile2 _ _ _ _

theorem noResetYm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoResetYm x.2 := by
  intro x hx
  simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noResetYm_north_tile2 _ _ _ _

theorem noResetYm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoResetYm x.2 := by
  intro x hx
  simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noResetYm_north_tile2 _ _ _ _

theorem noResetYm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoResetYm x.2 := by
  cases p
  · simp [rawStorePiece,noResetYm_startTile,noResetYm_bridgeStartTile,
      noResetYm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noResetYm_northRunTile false s b i
    · exact noResetYm_evenTerminal false s b (a,t) h
  · simp [rawStorePiece,noResetYm_startTile,noResetYm_startSecondTile,
      noResetYm_bridgeStartTile,noResetYm_northCornerTile]
    intro a t h
    rcases h with ⟨i,_,rfl⟩ | h
    · exact noResetYm_northRunTile true s b i
    · exact noResetYm_oddTerminal true s b (a,t) h

theorem noResetYm_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoResetYm t) :
    NoResetYm (changedStoreTile p s b q t) := by
  intro r key
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r key

theorem noResetYm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht := noResetYm_rawStorePiece p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · intro r key; simp [storeBridge,tile2,ym,xm,xp,yp,zm,zp]
    · simpa only [hbridge] using noResetYm_changedStoreTile p s b q t ht
  · simp only [hbridge,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl
    exact noResetYm_changedStoreTile p s b q t ht

theorem noResetYm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoResetYm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  simp only [excursionTile]
  split_ifs <;> simp

theorem noResetYm_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoResetYm (returnTile p s b i) := by
  intro q key
  simp only [returnTile]
  split_ifs <;> simp_all

theorem noResetYm_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoResetYm (changedReturnTile p s b i) := by
  intro q key
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noResetYm_returnTile p s b i q key

theorem noResetYm_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i,_,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noResetYm_changedReturnTile p s b i
    · intro q key; simp [returnBridge,tile2,ym,xm,xp,yp,zm,zp]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noResetYm_changedReturnTile p s b i

theorem noResetYm_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoResetYm t) :
    NoResetYm (changedLoTile p s b q t) := by
  intro r key
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht r key

theorem noResetYm_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoResetYm x.2 := by
  intro x hx
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noResetYm_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoResetYm t := by
      cases p
      · have hmem : (q,t) ∈ evenLoTail false s b := by simpa using hraw
        intro r key
        simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with h | h | h
        all_goals have htile := congrArg Prod.snd h
        all_goals simp only [Prod.snd] at htile
        all_goals rw [htile]
        all_goals simp [tile2,ym,xm,xp,yp,zm,zp]
      · have hmem : (q,t) ∈ oddLoTail true s b := by simpa using hraw
        intro r key
        simp only [oddLoTail,List.mem_cons,List.not_mem_nil,or_false] at hmem
        have ht := congrArg Prod.snd hmem
        simp only [Prod.snd] at ht
        rw [ht]
        simp [tile2,ym,xm,xp,yp,zm,zp]
    exact noResetYm_changedLoTile p s b q t ht

theorem noResetYm_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoResetYm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q key
  simp only [guideTile]
  split_ifs <;> simp

theorem noResetYm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoResetYm (forkTile p s b) := by
  intro q key
  simp [forkTile,ym,xm,xp,yp,zm,zp]

theorem station_noResetYm (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ stationPiece p s b) :
    NoResetYm x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hpair | hexc
        · rcases List.mem_append.mp hpair with hreader | hstore
          · exact noResetYm_readerPiece p s b x hreader
          · exact noResetYm_nativeStorePiece p s b x hstore
        · exact noResetYm_excursionPiece p s b x hexc
      · exact noResetYm_nativeReturnPiece p s b x hreturn
    · exact noResetYm_guidePiece p (nextState s b) x hguide
  · have he := List.mem_singleton.mp hfork
    subst x
    exact noResetYm_forkTile p s b

theorem resetHead_face (p : Parity) :
    resetHeadTile p ym = some (.resetStart p .live) := by
  cases p <;> decide +revert

theorem reset_role_receiver (p q : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role)
    (hf : roleTile q r ym = some (.resetStart p .live)) :
    roleTile q r = resetHeadTile p := by
  cases r with
  | tail i =>
      by_cases hi : i.val = 0
      · have he : i = ⟨0,by decide⟩ := Fin.ext hi
        subst i
        have hp : q = p := by
          change resetHeadTile q ym = some (.resetStart p .live) at hf
          rw [resetHead_face] at hf
          cases q <;> cases p <;> simp_all
        subst q
        rfl
      · simp only [roleTile,serialTile] at hf
        split_ifs at hf <;> simp_all [hi]
  | lowerFirst i =>
      exact False.elim (serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun j => .route q (.lowerEdge true j))
        (some (xm,.west q .entrance)) i (.resetStart p .live)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym hf)
  | lowerMiddle i =>
      exact False.elim (serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun j => .route q (.lowerEdge false j))
        (some (xm,.west q .entrance)) i (.resetStart p .live)
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym hf)
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun j => .route q (.headEdge j))
        none i (.resetStart p .live) (by simp) (by intro j; simp)
        (by intro d l h; cases h) ym
      have hne : ym ≠ zp := by decide
      have hfbase : serialTile (headPoints (-1)) (-1,8,5)
          (.route q .upperStart) (fun j => .route q (.headEdge j))
          none i ym = some (.resetStart p .live) := by
        simpa [roleTile,headTile,hne] using hf
      exact False.elim (hbase hfbase)
  | tailFork => simp [roleTile,tailForkTile,ym,xm,xp,yp,zm,zp] at hf
  | west i => simp [roleTile,westTile,ym,xm,xp,yp,zm,zp] at hf
  | middleFork => simp [roleTile,middleForkTile,ym,xm,xp,yp,zm,zp] at hf
  | gate bay => simp [roleTile,gateTile,ym,xm,xp,yp,zm,zp] at hf

theorem canonical_resetHead_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.resetStart p .live)) =
      {resetHeadTile p} := by
  have hs : stationFamily.fibre ym (some (.resetStart p .live)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,s,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
    exact station_noResetYm q s b (x,t) hx p .live hf
  have hr : routeRoleFamily.fibre ym (some (.resetStart p .live)) =
      {resetHeadTile p} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hf ⊢
      exact Finset.mem_singleton.mpr (reset_role_receiver p q r hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      refine ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,.tail ⟨0,by decide⟩),
          ?_⟩
      exact resetHead_face p
  have hb : bfLauncherFamily.fibre ym (some (.resetStart p .live)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    have hzm : ym ≠ zm := by decide
    have hxp : ym ≠ xp := by decide
    simp [bfLauncherTile,hzm,hxp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb]
  simpa using hr

theorem noDormantYm_roleTile (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) : NoDormantYm (roleTile p r) := by
  intro q st
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm,.route p .tailFork)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm,.west p .entrance)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm,.west p .entrance)) i (.resetStart q (.dormant st))
        (by simp) (by intro j; simp) (by intro d l h; cases h; simp) ym
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.resetStart q (.dormant st)) (by simp) (by intro j; simp)
        (by intro d l h; cases h) ym
      have hne : ym ≠ zp := by decide
      simpa [roleTile,headTile,hne] using hbase
  | tailFork => simp [roleTile,tailForkTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | west i => simp [roleTile,westTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile,middleForkTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile,gateTile,ym,xm,xp,yp,zm,zp] <;> split_ifs <;> simp_all

theorem canonical_dormantReset_fibre (p : Parity) (s : State) :
    canonicalFanFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
  have hs : stationFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,u,b,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
    exact station_noResetYm q u b (x,t) hx p (.dormant s) hf
  have hr : routeRoleFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact noDormantYm_roleTile q r p s hf
  have hb : bfLauncherFamily.fibre ym (some (.resetStart p (.dormant s))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    have hzm : ym ≠ zm := by decide
    have hxp : ym ≠ xp := by decide
    simp [bfLauncherTile,hzm,hxp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hr,hb]
  simp

theorem dormantReset_incoming_empty (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (p : Parity) (s : State) (b : Bool)
    (hnotdone : nextState s b ≠ .done) :
    Tile.ATAM.incomingTiles S (forkTile p s b) yp = ∅ := by
  ext t
  simp only [Finset.notMem_empty,iff_false]
  intro ht
  rw [Tile.ATAM.mem_incomingTiles] at ht
  obtain ⟨hstockt,hbond⟩ := ht
  have hface : forkTile p s b yp =
      some (.resetStart p (.dormant (nextState s b))) := by
    simp [forkTile,resetKey,hnotdone,yp,xm,zp]
  rw [hface] at hbond
  obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
  have hrecv : t ym = some (.resetStart p (.dormant (nextState s b))) := by
    calc
      t ym = t yp.opposite := rfl
      _ = some g := hg
      _ = some (.resetStart p (.dormant (nextState s b))) := he.symm
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr
      ⟨by simpa only [hstock] using hstockt,hrecv⟩
  rw [canonical_dormantReset_fibre] at hm
  exact Finset.notMem_empty t hm

/-- For a nonfinal source transition, the reset side needs a carried guard
only when its next state is `done`; otherwise the dormant reset port has no
canonical FAN receiver. -/
theorem fork_exit_nonfinal_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : nextState s b = .done → pos 31 2 0 ∈ occupied)
    (hfresh : pos 31 1 1 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),zp,
        (pos 31 1 1, readerTile p (nextState s b) false .lu)⟩ := by
  refine ⟨fork_zp_position,hfresh,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (nextLU_receiver_iff S hstock hpos p s b t).trans Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl hguide
    by_cases hy : d = yp
    · subst d
      by_cases hdone : nextState s b = .done
      · left
        rw [fork_yp_position]
        exact hguard hdone
      · right
        rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
        exact dormantReset_incoming_empty S hstock p s b hdone
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [forkTile,hm,hy,hd]

theorem resetHead_receiver_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (hdone : nextState s b = .done) (t : PhysicalTile 3 Label) :
    t ∈ Tile.ATAM.incomingTiles S (forkTile p s b) yp ↔
      t = resetHeadTile p := by
  have hf := canonical_resetHead_fibre p
  rw [Tile.ATAM.mem_incomingTiles]
  have hface : forkTile p s b yp = some (.resetStart p .live) := by
    simp [forkTile,resetKey,hdone,yp,xm,zp]
  rw [hface]
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t ym = some (.resetStart p .live) := by
      calc
        t ym = t yp.opposite := rfl
        _ = some g := hg
        _ = some (.resetStart p .live) := he.symm
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro he
    have hm : t ∈ canonicalFanFamily.fibre ym (some (.resetStart p .live)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr he
    obtain ⟨ht,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using ht,?_⟩
    exact (Tile.ATAM.GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.resetStart p .live,hrecv,rfl,hpos _⟩

/-- When the semantic successor is `done`, the fork's `yp` output enters the
live reset head. Carry blocks the unselected `zp` output. -/
theorem fork_exit_final_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (hdone : nextState s b = .done)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : pos 31 1 1 ∈ occupied)
    (hfresh : pos 31 2 0 ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),yp,
        (pos 31 2 0, resetHeadTile p)⟩ := by
  refine ⟨fork_yp_position,hfresh,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (resetHead_receiver_iff S hstock hpos p s b hdone t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hm : d = xm
    · subst d
      exact Or.inl hguide
    by_cases hz : d = zp
    · subst d
      left
      rw [fork_zp_position]
      exact hguard
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [forkTile,hm,hz,hd]

/-- The two source-selected fork exits use the actual driver destination.
The final branch carries the unused `zp` destination; a nonfinal branch
carries the unused `yp` destination only when the next state is `done`. -/
theorem fork_exit_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done)
    (occupied : Finset (Position 3))
    (hguide : nbr (pos 31 1 0) xm ∈ occupied)
    (hguard : (final = true ∨ nextState s b = .done) →
      (if final then pos 31 1 1 else pos 31 2 0) ∈ occupied)
    (hfresh : (if final then pos 31 2 0 else pos 31 1 1) ∉ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(pos 31 1 0, forkTile p s b),if final then yp else zp,
        (fanDriver p).exit s b final⟩ := by
  cases final
  · simpa [fanDriver] using fork_exit_nonfinal_localStep S hstock hpos p s b
      occupied hguide (by intro hdone; simpa using hguard (Or.inr hdone))
      (by simpa using hfresh)
  · simpa [fanDriver] using fork_exit_final_localStep S hstock hpos p s b
      (hlive rfl) occupied hguide (by simpa using hguard (Or.inl rfl))
      (by simpa using hfresh)

theorem forkPrefix_station (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ forkPrefix p s b) :
    m ∈ stationPiece p s b := by
  change m ∈ forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)]
  exact List.mem_append_left _ hm

theorem fork_guide_predecessor (p : Parity) (s : State) (b : Bool) :
    nbr (pos 31 1 0) xm ∈
      ((forkPrefix p s b).map Prod.fst).toFinset := by
  have hp : nbr (pos 31 1 0) xm = guidePos 62 := by decide
  rw [hp]
  have hm : (guidePos 62,guideTile p (nextState s b) (62 : Fin 63)) ∈
      guidePiece p (nextState s b) := by
    apply List.mem_map.mpr
    refine ⟨(62 : Fin 63),by simp,?_⟩
    simp [guidePos,guideIndex_eq 62 (by decide)]
  have hprefix : (guidePos 62,guideTile p (nextState s b) (62 : Fin 63)) ∈
      forkPrefix p s b := List.mem_append_right _ hm
  have hpos : guidePos 62 ∈ (forkPrefix p s b).map Prod.fst :=
    List.mem_map_of_mem hprefix
  simpa using hpos

theorem fork_guard_carried (p : Parity) (s : State) (b final : Bool)
    (h : final = true ∨ nextState s b = .done) :
    (if final then pos 31 1 1 else pos 31 2 0) ∈
      (fanDriver p).carried s b final := by
  cases final
  · rcases h with h | hdone
    · cases h
    · simp [fanDriver,hdone]
  · simp [fanDriver]

theorem fork_exit_fresh (p : Parity) (s : State) (b final : Bool) :
    (if final then pos 31 2 0 else pos 31 1 1) ∉
      forkOccupied p s b final := by
  have hexit : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (stationPiece p s b).map Prod.fst := by
    cases final with
    | false => simpa [fanDriver] using driver_exit_not_mem p s b false
    | true => simpa [fanDriver] using driver_exit_not_mem p s b true
  have hprefix : (if final then pos 31 2 0 else pos 31 1 1) ∉
      ((forkPrefix p s b).map Prod.fst).toFinset := by
    intro hm
    have hlist : (if final then pos 31 2 0 else pos 31 1 1) ∈
        (forkPrefix p s b).map Prod.fst := by simpa using hm
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hlist
    apply hexit
    exact List.mem_map.mpr ⟨m,forkPrefix_station p s b m hm,he⟩
  have hcarry : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (fanDriver p).carried s b final := by
    cases final <;> cases b <;> simp [fanDriver,readGuard,pos] <;>
      split_ifs <;> simp [pos]
  have hparent : (if final then pos 31 2 0 else pos 31 1 1) ∉
      (fanDriver p).parent s b final := by
    cases final <;> simp [fanDriver,pos]
  simp only [forkOccupied,Finset.mem_union,not_or]
  exact ⟨⟨hcarry,hparent⟩,hprefix⟩

/-- The conditional fork certificate uses exactly the driver's carried and
parent positions plus cells of the source prefix before the fork. -/
theorem fork_exit_source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done) :
    LocalStepOK S (canonicalIndex S.tileSet) (forkOccupied p s b final)
      ⟨(pos 31 1 0,forkTile p s b),if final then yp else zp,
        (fanDriver p).exit s b final⟩ := by
  apply fork_exit_localStep S hstock hpos p s b final hlive
  · exact Finset.mem_union_right _ (fork_guide_predecessor p s b)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (fork_guard_carried p s b final h))
  · exact fork_exit_fresh p s b final

/-- The source-selected fork and exit form the two-move branch route, with
precisely the actual carried and parent blockers plus the preceding station
cells. -/
theorem fork_exit_branch_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → nextState s b = .done) :
    RouteOK S (canonicalIndex S.tileSet) (forkOccupied p s b final)
      [(pos 31 1 0,forkTile p s b),(fanDriver p).exit s b final] := by
  exact ⟨⟨if final then yp else zp,
    fork_exit_source_localStep S hstock hpos p s b final hlive⟩,trivial⟩

end Tile.Construction.Passes.Fan.StationRoute



end

-- source: Tile.Construction.Passes.Fan.DriverRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.DriverRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StationRoute

open Tile.Construction.Passes.Fan.GuideCompose

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem blockers_eq (p : Parity) (s : State) (b final : Bool) :
    (fanDriver p).carried s b final ∪ (fanDriver p).parent s b final =
      readerInitial b ∪ extraGuard s b final := by
  ext q
  cases final <;> by_cases hd : nextState s b = .done <;>
    simp [fanDriver,readerInitial,readGuard,extraGuard,hd,
      Finset.mem_insert] <;> tauto

theorem guard_fresh_station (p : Parity) (s : State) (b final : Bool) :
    ∀ m ∈ stationPiece p s b, m.1 ∉ extraGuard s b final := by
  intro m hm hg
  have hp : m.1 ∈ (stationPiece p s b).map Prod.fst := List.mem_map_of_mem hm
  cases hf : final with
  | true =>
    have hn := Tile.Construction.Passes.Fan.Positions.driver_exit_not_mem p s b false
    have he : m.1 = pos 31 1 1 := by simpa [extraGuard,hf] using hg
    exact hn (by simpa [fanDriver,he] using hp)
  | false =>
    by_cases hd : nextState s b = .done
    · have hn := Tile.Construction.Passes.Fan.Positions.driver_exit_not_mem p s b true
      have he : m.1 = pos 31 2 0 := by simpa [extraGuard,hf,hd] using hg
      exact hn (by simpa [fanDriver,he] using hp)
    · simp [extraGuard,hf,hd] at hg

theorem occupiedAfter_union (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    occupiedAfter A xs = A ∪ (xs.map Prod.fst).toFinset := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.toFinset_cons]
    ext q
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

theorem station_as_forkPrefix (p : Parity) (s : State) (b : Bool) :
    stationPiece p s b = forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)] := by
  rfl

/-- The concrete route required by the structural FAN driver's `Obligations.route`.
The initial blockers are exactly the driver's carried and parent sets. -/
theorem fan_obligations_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true → (fanDriver p).live s b = true) :
    RouteOK S (canonicalIndex S.tileSet)
      ((fanDriver p).carried s b final ∪ (fanDriver p).parent s b final)
      ((fanDriver p).template s b ++ [(fanDriver p).exit s b final]) := by
  let blockers := (fanDriver p).carried s b final ∪ (fanDriver p).parent s b final
  have hstation := stationPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    (readerInitial b) (extraGuard s b final) (stationPiece p s b)
    hstation (guard_fresh_station p s b final)
  have hroute : RouteOK S (canonicalIndex S.tileSet) blockers
      (stationPiece p s b) := by
    simpa only [blockers,blockers_eq] using hext
  have hpre : RouteOK S (canonicalIndex S.tileSet) blockers
      (forkPrefix p s b ++ [(pos 31 1 0,forkTile p s b)]) := by
    simpa only [station_as_forkPrefix] using hroute
  have hlive' : final = true → nextState s b = .done := by
    intro hf
    have h := hlive hf
    simpa only [fanDriver,decide_eq_true_eq] using h
  have hpost := fork_exit_branch_route S hstock hpos p s b final hlive'
  have hocc : occupiedAfter blockers (forkPrefix p s b) = forkOccupied p s b final := by
    simp only [occupiedAfter_union,blockers,forkOccupied]
  rw [← hocc] at hpost
  have h := route_splice S (canonicalIndex S.tileSet) blockers
    (forkPrefix p s b) (pos 31 1 0,forkTile p s b)
    [(fanDriver p).exit s b final] hpre hpost
  change RouteOK S (canonicalIndex S.tileSet) blockers
    (stationPiece p s b ++ [(fanDriver p).exit s b final])
  rw [station_as_forkPrefix]
  simpa only [List.append_assoc,List.singleton_append] using h

end Tile.Construction.Passes.Fan.DriverRoute



end

-- source: Tile.Construction.Passes.Fan.ReleaseHandoff
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralTranslate

/-- At the source's last station column, the tail begins with the same tile
that the station pass declares as its final reset handoff. -/
theorem resetHead_tailFirst (p : Parity) :
    (tailPiece p 31).head? = some (pos 31 2 0, resetHeadTile p) := by
  cases p <;> decide

end Tile.Construction.Passes.Fan.ReleaseHandoff



end

-- source: Tile.Construction.Passes.Fan.ReleaseExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noRoute_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .route q w) (h₂ : ∀ q w, g₂ ≠ .route q w) :
    NoRoute (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoRoute (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noRoute_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoRoute (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noRoute_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoRoute (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noRoute_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoRoute x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noRoute_readerTile p s b r

theorem noRoute_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_guideTile p s i

theorem noRoute_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_excursionTile p s b i

theorem noRoute_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoRoute (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noRoute_tile2
  · intro q w; simp
  · intro q w; simp

theorem noRoute_startTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startTile p s b) := by
  cases p <;> exact noRoute_north_tile2 _ _ _ _

theorem noRoute_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startSecondTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (bridgeStartTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (northCornerTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoRoute (northRunTile p s b i) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoRoute x.2 := by
  cases p
  · simp [rawStorePiece, noRoute_startTile, noRoute_bridgeStartTile,
      noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile false s b i
    · exact noRoute_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noRoute_startTile, noRoute_startSecondTile,
      noRoute_bridgeStartTile, noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile true s b i
    · exact noRoute_oddTerminal true s b (a, t) h

theorem noRoute_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noRoute_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noRoute_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoRoute t := noRoute_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_north_tile2 _ _ _ _
    · simpa only [hbridge] using noRoute_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noRoute_changedStoreTile p s b q t ht

theorem noRoute_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noRoute_returnTile p s b i e q w

theorem noRoute_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noRoute_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noRoute_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noRoute_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_changedReturnTile p s b i
    · exact noRoute_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noRoute_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noRoute_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noRoute_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoRoute t := by
      cases p
      · exact noRoute_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noRoute_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noRoute_changedLoTile p s b q t ht

theorem noRoute_forkTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoRoute x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noRoute_readerPiece p s b x hreader
  · exact noRoute_nativeStorePiece p s b x hstore
  · exact noRoute_excursionPiece p s b x hexcursion
  · exact noRoute_nativeReturnPiece p s b x hreturn

theorem noRoute_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoRoute x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noRoute_nativeStationPiece p s b x hnative
  · exact noRoute_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noRoute_forkTile p s b

theorem stationFamily_noRoute (e : Direction 3) (q : Parity) (w : RoutePort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.route q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noRoute_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

end Tile.Construction.Passes.Fan.ReleaseExclusion



end

-- source: Tile.Construction.Passes.Fan.ReleaseTailPrefix
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

theorem tailEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.tailEdge k)) := by
  intro a b h
  exact RoutePort.tailEdge.inj ((Label.route.inj h).2)

/-- The source tail's finite geometry has reverse incoming faces at every
edge, including the corners. -/
theorem tail_reverse (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    toward (point (tailPoints 31) (tailNext i hi)) (point (tailPoints 31) i) =
      (tailDirection i hi).opposite := by
  revert i hi
  decide

/-- A route role carrying a private tail edge on its receiver face is the
successor tail role; the current row cannot receive its own outgoing edge. -/
theorem routeRole_tailEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (hface : roleTile q r (tailDirection i hi).opposite =
      some (.route p (.tailEdge i.val))) :
    q = p ∧ r = .tail (tailNext i hi) := by
  cases r with
  | tail j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) j i.val (tailDirection i hi).opposite
        (by simp) (tailEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, by exact congrArg Role.tail (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
          (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i
          (tailDirection i hi).opposite = _ at hface
        exact False.elim (serialTile_no_own_edge (tailPoints 31) (31,1,0)
          (.resetStart p .live) (fun k => .route p (.tailEdge k))
          (some (xm, .route p .tailFork)) i hi (by simp)
          (tailEdge_injective p) hface)
    · have h := serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart q .live) (fun k => .route q (.tailEdge k))
        (some (xm, .route q .tailFork)) j (.route p (.tailEdge i.val))
        (by simp) (by intro k; simp [hqp])
        (by intro d g hf; cases hf; simp) (tailDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.tailEdge i.val)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) (tailDirection i hi).opposite
    by_cases hd : (tailDirection i hi).opposite = zp
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      split at hface <;> simp_all
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile, westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile, gateTile] at hface; split_ifs at hface <;> simp_all

/-- The receiver fibre of each private tail edge is a singleton in the
complete canonical stock; station and BF launchers have no route labels. -/
theorem canonical_tailEdge_fibre (p : Parity)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    canonicalFanFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
  have hr : routeRoleFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hr
      rw [← hr] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      refine ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily
          (p,.tail (tailNext i hi)), ?_⟩
      change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
        (tailNext i hi) (tailDirection i hi).opposite = _
      exact serial_next_receiver (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) i hi (tail_reverse i hi)
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.tailEdge i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (tailDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

/-- The producer's private edge points to the next source cell. -/
theorem tail_neighbor (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    nbr (tailPosition i) (tailDirection i hi) = tailPosition (tailNext i hi) := by
  revert i hi
  decide

/-- The next source cell is absent from the occupied prefix. -/
theorem tail_next_vacant (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ∉ tailOccupied i := by
  revert i hi
  decide

/-- The current row exposes precisely its next private edge on the source
forward face. -/
theorem tail_outgoing (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    roleTile p (.tail i) (tailDirection i hi) =
      some (.route p (.tailEdge i.val)) := by
  cases p
  all_goals revert i hi; decide

/-- Every nonforward face is either blank or faces an already occupied
source prefix cell (the reset parent at index zero). -/
theorem tail_other_guard (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) (d : Direction 3)
    (hd : d ≠ tailDirection i hi) :
    nbr (tailPosition i) d ∈ tailOccupied i ∨ roleTile p (.tail i) d = none := by
  cases p
  all_goals revert i hi d hd; decide

/-- Physical incoming membership transports the canonical singleton fibre
through the actual glue and stock equations. -/
theorem mem_tail_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail i)) (tailDirection i hi) ↔
      t = roleTile p (.tail (tailNext i hi)) := by
  rw [mem_incomingTiles, tail_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (tailDirection i hi).opposite)
    (some (.route p (.tailEdge i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (tailDirection i hi).opposite =
        some (.route p (.tailEdge i.val)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) := by
      rw [canonical_tailEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.tailEdge i.val),hface,rfl,hpos _⟩

/-- Every pre-fork source tail edge satisfies the indexed singleton-step
contract with the exact carried reset-parent blocker. -/
theorem tail_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupied i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tail_neighbor i hi
  · exact tail_next_vacant i hi
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tail_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases tail_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem tailOccupied_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupied (tailNext i hi) = insert (tailPosition i) (tailOccupied i) := by
  revert i hi
  decide

theorem tailMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (tailPoints 31).length) :
    tailMoveNat p k = tailMove p ⟨k,hk⟩ := by
  simp [tailMoveNat, hk]

/-- The source tail list is the bounded role sequence used above. -/
theorem tailPiece_eq_moves (p : Parity) :
    tailPiece p 31 =
      ((List.range' 0 (tailPoints 31).length).map (tailMoveNat p)) := by
  cases p <;> rfl

end Tile.Construction.Passes.Fan.ReleaseTailPrefix



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

theorem serial_singleton (a : Move) : Serial [a] := fun _ h => absurd h (by simp)

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fan.ReleaseForkBranch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Both branches are exposed by the source's physical fork tile. -/
theorem fork_lower_face (p : Parity) :
    tailForkTile p zm = some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The lower route begins one cell beneath the fork. -/
theorem lowerFirst_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) zp =
      some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The reusable head role can also receive immediately above the fork.
Its source placement is later translated, but its physical six-face tile is
already present in the canonical local stock. -/
theorem headFirst_receiver (p : Parity) :
    roleTile p (.head headFirstIndex) zm =
      some (.route p .upperStart) := by
  cases p <;> decide

end Tile.Construction.Passes.Fan.ReleaseForkBranch



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

theorem serial_cons_iff : ∀ (x : Move) (l : List Move), Serial (x :: l) ↔ Ch x l
  | x, [] => ⟨fun _ => trivial, fun _ => Tile.Construction.Intake.DeliveryLinks.serial_singleton x⟩
  | x, y :: l => by
    have ih := serial_cons_iff y l
    constructor
    · intro h
      refine ⟨h 0 (by simp), ih.mp ?_⟩
      intro i hi
      exact h (i + 1) (by simp at hi ⊢; omega)
    · rintro ⟨hxy, hch⟩ i hi
      cases i with
      | zero => exact hxy
      | succ i =>
        have := ih.mpr hch i (by simp at hi ⊢; omega)
        simpa using this

theorem ch_glue : ∀ {x y : Move} {l m : List Move}, Ch x (l ++ [y]) → Ch y m → Ch x (l ++ y :: m)
  | _, _, [], _, h, hm => ⟨h.1, hm⟩
  | _, _, _ :: _, _, h, hm => ⟨h.1, ch_glue h.2 hm⟩

theorem path_glue {l m : List Move} {y z : Move} (hl : PathTo l y) (hm : PathTo m z)
    (hh : m.head? = some y) : PathTo (l ++ m) z := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      show Ch x ((t ++ y' :: m) ++ [z])
      rw [List.append_assoc, List.cons_append]
      exact ch_glue hl hm

theorem serial_of_path {l m : List Move} {y : Move} (hl : PathTo l y) (hm : Serial m)
    (hh : m.head? = some y) : Serial (l ++ m) := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      rw [List.cons_append, serial_cons_iff]
      exact ch_glue hl ((serial_cons_iff y' m).mp hm)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

/-- Serial pieces along `Fin (n+1)`, each ending at the first tile of the next. -/
theorem path_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move) (x : Fin (n+1) → Move),
    (∀ c, PathTo (g c) (x c)) → (∀ c : Fin n, (g c.succ).head? = some (x c.castSucc)) →
    PathTo ((List.finRange (n+1)).flatMap g) (x (Fin.last n))
  | 0, g, x, h1, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, x, h1, h2 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := path_flatMap_succ n (fun c => g c.succ) (fun c => x c.succ) (fun c => h1 c.succ)
      (fun c => by
        have h := h2 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    refine path_glue (h1 0) ih ?_
    have h := h2 0
    have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
    rw [h0] at h
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact head?_append_of h

/-- Serial pieces along `Fin n` (`0 < n`). -/
theorem path_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) (x : Fin n → Move)
    (h1 : ∀ c, PathTo (g c) (x c))
    (h2 : ∀ c d : Fin n, d.val = c.val + 1 → (g d).head? = some (x c)) :
    PathTo ((List.finRange n).flatMap g) (x ⟨n-1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have h := path_flatMap_succ m g x h1 (fun c => h2 c.castSucc c.succ (by simp))
  have hl : (Fin.last m) = ⟨m + 1 - 1, by omega⟩ := Fin.ext (by simp)
  rwa [hl] at h

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Fan.ReleaseForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

theorem lowerFirst_later_ne_start (p : Parity)
    (j : Fin (lowerPoints true 31).length) (hj : j.val ≠ 0) :
    roleTile p (.lowerFirst j) zp ≠
      some (.route p (.lowerStart true)) := by
  intro hface
  simp only [roleTile,serialTile] at hface
  split_ifs at hface <;> simp_all

/-- In the route role grammar, only the first lower row receives the
tail-fork's selected lowerStart port on `zp`. -/
theorem routeRole_lowerStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zp = some (.route p (.lowerStart true))) :
    q = p ∧ r = .lowerFirst lowerFirstIndex := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = lowerFirstIndex := Fin.ext hj
        exact ⟨rfl, congrArg Role.lowerFirst he⟩
      · exact False.elim (lowerFirst_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
        (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf; simp) zp
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p (.lowerStart true))
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.lowerStart true)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) zp
    simp only [roleTile,headTile,if_pos rfl] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => exact False.elim (h (by simpa only [hb] using hface))
    | some bay => simp only [hb] at hface; cases hface
  | tailFork => simp [roleTile,tailForkTile,zp,xp,zm] at hface
  | middleFork => simp [roleTile,middleForkTile,zp,xp,zm] at hface
  | west j => simp [roleTile,westTile,zp,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zp,zm] at hface

/-- The selected lower port has exactly one physical receiver in the
canonical FAN-local stock. -/
theorem canonical_lowerStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
  have hr : routeRoleFamily.fibre zp (some (.route p (.lowerStart true))) =
      {roleTile p (.lowerFirst lowerFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
        (.lowerFirst lowerFirstIndex),lowerFirst_receiver p⟩
  have hs : stationFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zp p (.lowerStart true) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zp (some (.route p (.lowerStart true))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zp = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

/-- The selected lower receiver relation remains a singleton after actual
glue-strength and stock transport. -/
theorem mem_fork_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (tailForkTile p) zm ↔
      t = roleTile p (.lowerFirst lowerFirstIndex) := by
  rw [mem_incomingTiles,fork_lower_face]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.lowerStart true)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t zp = some (.route p (.lowerStart true)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart true))) := by
      rw [canonical_lowerStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerStart true),hface,rfl,hpos _⟩

theorem fork_lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) forkOccupied
      ⟨(pos 31 8 5,tailForkTile p),zm,
        (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · change pos 31 8 4 ∉ forkOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_fork_lower_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos 31 8 5) xp ∈ forkOccupied
      decide
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 5) zp ∈ forkOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hxp (by decide))
      | exact False.elim (hzp (by decide))
      | (cases p <;> decide)

end Tile.Construction.Passes.Fan.ReleaseForkJoint



end

-- source: Tile.Construction.Passes.Fan.ReleaseTailFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseForkJoint

/-- A route role receiving tailFork on the east face is the physical fork
role itself; the final tail row exposes that port only on its west face. -/
theorem routeRole_tailFork_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.route p .tailFork)) :
    q = p ∧ r = .tailFork := by
  cases r with
  | tail j =>
    have h := serialTile_ne_face (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .tailFork) xp
      (by simp) (by intro k; simp)
      (by intro d g hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p .tailFork) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) xp
    simp only [roleTile,headTile,show xp ≠ zp by decide,↓reduceIte] at hface
    exact False.elim (h hface)
  | tailFork =>
    have hp : q = p := by
      simpa [roleTile,tailForkTile,xp] using hface
    exact ⟨hp,rfl⟩
  | middleFork => simp [roleTile,middleForkTile,xp] at hface
  | west j => simp [roleTile,westTile,xp] at hface
  | gate bay => simp [roleTile,gateTile,xp,zp,zm] at hface

theorem canonical_tailFork_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
  have hr : routeRoleFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailFork_receiver q p r hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p .tailFork,
        by cases p <;> decide⟩
  have hs : stationFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute xp p .tailFork t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q xp = _ at hface
    simpa [bfLauncherTile,xp,zm] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_tailFork_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail tailLastIndex)) xm ↔
      t = tailForkTile p := by
  have hout : roleTile p (.tail tailLastIndex) xm = some (.route p .tailFork) := by
    cases p <;> decide
  rw [mem_incomingTiles,hout]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.route p .tailFork))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.route p .tailFork) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailFork_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) := by
      rw [canonical_tailFork_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .tailFork,hface,rfl,hpos _⟩

/-- The final serial tail edge has a unique fork receiver, with its earlier
tail predecessor occupied. The upper guide blocker is carried for the next
step but is not needed to guard the last tail row. -/
theorem tailLast_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) tailLastOccupied
      ⟨(tailPosition tailLastIndex,roleTile p (.tail tailLastIndex)),xm,
        (pos 31 8 5,tailForkTile p)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (tailPosition tailLastIndex) xm = pos 31 8 5
    decide
  · change pos 31 8 5 ∉ tailLastOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tailFork_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hprev : d = ym
    · subst d
      left
      change nbr (tailPosition tailLastIndex) ym ∈ tailLastOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ xm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hprev (by decide))
      | (cases p <;> decide)

/-- The occupied set after the last tail row is exactly the fork joint's
carried set: the reset parent, earlier tail, final tail, and guide blocker. -/
theorem forkOccupied_eq_tailLast :
    forkOccupied = insert (tailPosition tailLastIndex) tailLastOccupied := by
  simp only [forkOccupied,tailLastOccupied,Finset.insert_comm]

/-- The two physical handoffs at the tail fork use the same carried blocker. -/
theorem tailLast_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) tailLastOccupied
      [tailMove p tailLastIndex,
       (pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))] := by
  change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
    tailLastOccupied
    ⟨tailMove p tailLastIndex,out,(pos 31 8 5,tailForkTile p)⟩) ∧
    RouteOK S (canonicalIndex S.tileSet)
      (insert (tailPosition tailLastIndex) tailLastOccupied)
      [(pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]
  constructor
  · exact ⟨xm,tailLast_fork_localStep S hstock hpos p⟩
  · rw [← forkOccupied_eq_tailLast]
    exact ⟨⟨zm,fork_lower_localStep S hstock hpos p⟩,trivial⟩

theorem tail_next_ne_guide (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ≠ pos 31 8 6 := by
  revert i hi
  decide

theorem tail_localStep_withGuide (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  obtain ⟨hn,hvac,hfiber,hguard⟩ := tail_localStep S hstock hpos p i hi
  refine ⟨hn,?_,hfiber,?_⟩
  · simp only [tailOccupiedWithGuide,Finset.mem_insert,not_or]
    exact ⟨tail_next_ne_guide i hi,hvac⟩
  · intro d hd
    rcases hguard d hd with hocc | hblank
    · exact Or.inl (Finset.mem_insert_of_mem hocc)
    · exact Or.inr hblank

theorem tailOccupiedWithGuide_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupiedWithGuide (tailNext i hi) =
      insert (tailPosition i) (tailOccupiedWithGuide i) := by
  simp only [tailOccupiedWithGuide,tailOccupied_succ i hi,Finset.insert_comm]

/-- The bounded source tail continues through the physical fork and the
selected lower attachment, carrying the already occupied station guide cell. -/
theorem tail_range_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (tailPoints 31).length)
    (hend : k + n = (tailPoints 31).length) :
    RouteOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide ⟨k,hk⟩)
      (((List.range' k n).map (tailMoveNat p)) ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hlast : k = tailLastIndex.val := by
        simp only [tailLastIndex] at *
        omega
      subst k
      have hfin : (⟨tailLastIndex.val,hk⟩ : Fin (tailPoints 31).length) =
          tailLastIndex := Fin.ext rfl
      simpa only [List.range'_succ,List.range'_zero,List.map_cons,
        List.map_nil,List.nil_append,tailMoveNat_eq p tailLastIndex.val hk,
        hfin,tailOccupiedWithGuide,tailLastOccupied,List.cons_append] using
        tailLast_fork_lower_route S hstock hpos p
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (tailOccupiedWithGuide ⟨k,hk⟩)
        ⟨tailMoveNat p k,out,tailMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        refine ⟨tailDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [tailMoveNat_eq p k hk,tailMoveNat_eq p (k+1) hk1,
          tailNext] using tail_localStep_withGuide S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        have h := ih (k+1) hk1 (by omega)
        rw [tailMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (tailPosition ⟨k,hk⟩) (tailOccupiedWithGuide ⟨k,hk⟩)) _
        rw [← tailOccupiedWithGuide_succ ⟨k,hk⟩ hk1]
        change RouteOK S (canonicalIndex S.tileSet)
          (tailOccupiedWithGuide ⟨k+1,hk1⟩)
          (((List.range' (k+1) (n+1)).map (tailMoveNat p)) ++
            [(pos 31 8 5,tailForkTile p),
             (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))])
        exact h

theorem tailPiece_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 8 6,pos 31 1 0}
      (tailPiece p 31 ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  have h := tail_range_fork_lower_route S hstock hpos p
    (tailPoints 31).length 0 (by decide) (by omega)
  simpa only [tailPiece_eq_moves,tailOccupiedWithGuide,tailOccupied,
    List.take_zero,List.map_nil,List.toFinset_nil,Finset.insert_empty,
    ] using h

end Tile.Construction.Passes.Fan.ReleaseTailFork



end

-- source: Tile.Construction.Passes.Fan.HeadBays
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadBays

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem bay_source_point (k : Bay) :
    point (headPoints (-1)) (bayForkIndex k) =
      (-1, 18, -(1 + 21 * (k.val : Int))) ∧
    forkBay (-1) (point (headPoints (-1)) (bayForkIndex k)) = some k := by
  fin_cases k <;> decide +kernel

theorem continuing_source_point (k : Fin 2) :
    point (headPoints (-1)) (bayNextIndex k) =
      (-1, 18, -(2 + 21 * (k.val : Int))) := by
  fin_cases k <;> decide +kernel

theorem bay_gate_face (p : Parity) (k : Bay) :
    roleTile p (.head (bayForkIndex k)) zp = some (.gateWire p k) := by
  fin_cases k <;> cases p <;> decide +kernel

theorem bay_gate_receiver (p : Parity) (k : Bay) :
    roleTile p (.gate k) zm = some (.gateWire p k) := by
  fin_cases k <;> cases p <;> decide +kernel

theorem continuing_faces (p : Parity) (k : Fin 2) :
    roleTile p (.head (bayForkIndex (continuingBay k))) zm =
        some (.route p (.headEdge (bayForkNat (continuingBay k)))) ∧
    roleTile p (.head (bayNextIndex k)) zp =
        some (.route p (.headEdge (bayForkNat (continuingBay k)))) := by
  fin_cases k <;> cases p <;> decide +kernel

end Tile.Construction.Passes.Fan.HeadBays



end

-- source: Tile.Construction.Passes.Fan.HeadPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Prefix.PolylineAdjacency

theorem axisSegment_eq (a b : Pt) :
    axisSegment a b = Tile.Construction.Prefix.Guide.axisSegment a b := rfl

theorem toward_eq (a b : Pt) :
    toward a b = Tile.Construction.Prefix.NativeReturn.toward a b := rfl

theorem polyline_eq (xs : List Pt) :
    polyline xs = Tile.Construction.Prefix.Guide.polyline xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [polyline, Tile.Construction.Prefix.Guide.polyline,
        axisSegment_eq, ih]

theorem q6_polyline_flatMap (xs : List Pt) :
    Tile.Construction.Prefix.Guide.polyline xs =
      match xs with
      | [] => []
      | a :: _ => a :: (xs.zip xs.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [Tile.Construction.Prefix.Guide.polyline, ih]
      simp

/-- Adjoining waypoint pairs meet and each source axis segment has a first
step. This finite check ranges over the twenty source corner pairs. -/
theorem head_goodSegments : GoodSegments headSegments := by decide

theorem head_flatMap_head :
    (headSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((-2,8,6) : Pt) := by decide

theorem head_first_link :
    Link ((-1,8,6) : Pt) ((-2,8,6) : Pt) := by decide

/-- The source waypoint expansion, with each segment excluding its starting
corner and including its endpoint. -/
theorem headPoints_eq_segments :
    headPoints (-1) = [((-1,8,6) : Pt)] ++
      headSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [headPoints]
  change polyline headCorners = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

/-- Every consecutive pair of the complete head polyline is adjacent, via
source waypoint composition rather than a full-index cell calculation. -/
theorem head_chain : Chain (headPoints (-1)) := by
  let ys := headSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ head_goodSegments
  have hjoin : ∀ q r, ([((-1,8,6) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((-1,8,6) : Pt) := by simpa using hq.symm
    have hr' : r = ((-2,8,6) : Pt) := by
      rw [show ys.head? = some ((-2,8,6) : Pt) from head_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact head_first_link
  have hc := chain_append [((-1,8,6) : Pt)] ys (by trivial) hys hjoin
  simpa only [headPoints_eq_segments] using hc

/-- Every waypoint segment is monotone in one coordinate, so it does not
repeat one of its own source cells. -/
theorem head_segment_nodup :
    ∀ ab ∈ headSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide

/-- Distinct source waypoint segments have disjoint half-open cell ranges.
This is a check of the thirty source waypoint pairs, not the full head list. -/
theorem head_segment_pairwise :
    headSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : headSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem head_first_fresh :
    ∀ ab ∈ headSegments,
      ((-1,8,6) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide

/-- The source head never revisits a lattice cell. This composes the
half-open waypoint segment disjointness with the first corner. -/
theorem headPoints_nodup : (headPoints (-1)).Nodup := by
  rw [headPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((-1,8,6) : Pt) ∉ headSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (headSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (head_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨head_segment_nodup, head_segment_pairwise⟩⟩)

end Tile.Construction.Passes.Fan.HeadPolyline



end

-- source: Tile.Construction.Passes.Fan.HeadSegments
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Prefix.PolylineAdjacency

theorem ptPos_injective :
    Function.Injective (fun q : Pt => pos q.1 q.2.1 q.2.2) := by
  intro a b h
  apply Prod.ext
  · have hx := congrFun h 0
    simpa [pos] using hx
  · apply Prod.ext
    · have hy := congrFun h 1
      simpa [pos] using hy
    · have hz := congrFun h 2
      simpa [pos] using hz

theorem headPosition_injective
    (i j : Fin (headPoints (-1)).length)
    (h : headPosition i = headPosition j) : i = j := by
  have hp : point (headPoints (-1)) i = point (headPoints (-1)) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff headPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem head_parent_fresh :
    ((-1,8,5) : Pt) ∉ headPoints (-1) := by
  rw [headPoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ headSegments,
        ((-1,8,5) : Pt) ∉
          Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by decide
    exact (hfresh ab hab) hseg

theorem head_reverse (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    toward (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) = (headDirection i hi).opposite := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) i)
      (point (headPoints (-1)) (headNext i hi))).opposite at hrev
  simpa only [headDirection, toward_eq] using hrev

theorem head_neighbor (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    nbr (headPosition i) (headDirection i hi) =
      headPosition (headNext i hi) := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (headPosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) i) (point (headPoints (-1)) (headNext i hi))) =
    headPosition (headNext i hi) at hg
  simpa only [headDirection, toward_eq] using hg

/-- The successor is outside the source prefix and distinct from the entry
parent, by the waypoint-segment disjointness theorem. -/
theorem head_next_vacant (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    headPosition (headNext i hi) ∉ headOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (headPoints (-1)) (headNext i hi) = ((-1,8,5) : Pt) :=
      ptPos_injective (by simpa only [headPosition] using hparent)
    exact head_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (headNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (headPoints (-1)).length := by omega
    have hpos : headPosition ⟨j,hjb⟩ = headPosition (headNext i hi) := by
      simpa only [headPositionNat, dif_pos hjb] using he
    have hidx := headPosition_injective ⟨j,hjb⟩ (headNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [headNext, Fin.val_mk] at hv
    omega

end Tile.Construction.Passes.Fan.HeadSegments



end

-- source: Tile.Construction.Passes.Fan.HeadFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.HeadSegments

theorem headEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.headEdge k)) := by
  intro a b h
  exact RoutePort.headEdge.inj ((Label.route.inj h).2)

/-- A head private edge can never arise from a gate override; on any face
carrying it the head role equals its underlying serial source tile. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.headEdge k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.headEdge k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- A head cell carries a gate exactly at the three fork points. -/
theorem forkBay_point_of_some (q : Pt) (k : Bay)
    (h : forkBay (-1) q = some k) :
    q = (-1,18,-1) ∨ q = (-1,18,-22) ∨ q = (-1,18,-43) := by
  unfold forkBay at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- The head edge entering a fork cell (source indices 49, 92, 135) does not run along `z`:
three closed one-cell facts, checked by the kernel. -/
theorem fork_entry_ne_zp (n : Nat) (hn : n = 48 ∨ n = 91 ∨ n = 134)
    (h1 : n < (headPoints (-1)).length) (h2 : n + 1 < (headPoints (-1)).length) :
    (headDirection ⟨n, h1⟩ h2).opposite ≠ zp := by
  rcases hn with rfl | rfl | rfl <;> decide +kernel +revert

/-- The serial head source reverses every next-row edge: the serial receiver lemma, and the
gate override of `headTile` (on `+z` at the three forks) never meets an incoming head edge. -/
theorem head_receiver (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    roleTile p (.head (headNext i hi)) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) := by
  have hbase : serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none (headNext i hi) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) :=
    serial_next_receiver (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none i hi (head_reverse i hi)
  simp only [roleTile, headTile]
  by_cases hz : (headDirection i hi).opposite = zp
  · rw [if_pos hz]
    cases hb : forkBay (-1) (point (headPoints (-1)) (headNext i hi)) with
    | none => exact hbase
    | some k =>
      exfalso
      have hidx : i.val + 1 = 49 ∨ i.val + 1 = 92 ∨ i.val + 1 = 135 := by
        rcases forkBay_point_of_some _ k hb with hpoint | hpoint | hpoint
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 0 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                0).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 1 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                1).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 2 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                2).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
      exact fork_entry_ne_zp i.val (by omega) i.isLt hi hz
  · rw [if_neg hz]
    exact hbase

/-- The head route role is the only role type that can expose the private
head edge on a receiver face. Its source index is the successor index. -/
theorem routeRole_headEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hface : roleTile q r (headDirection i hi).opposite =
      some (.route p (.headEdge i.val))) :
    q = p ∧ r = .head (headNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (headDirection i hi).opposite hface
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun n => .route p (.headEdge n)) none
        j i.val (headDirection i hi).opposite
        (by simp) (headEdge_injective p)
        (by intro d g hf; cases hf) hs
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.head (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun n => .route p (.headEdge n)) none
          i hi (by simp) (headEdge_injective p) hs)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun n => .route q (.headEdge n)) none
        j (.route p (.headEdge i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf)
        (headDirection i hi).opposite
      exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private head edge has exactly the next source head tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_headEdge_fibre (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    canonicalFanFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
  have hr : routeRoleFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_headEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily
          (p,.head (headNext i hi)),
        head_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.headEdge i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (headDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.HeadFibre



end

-- source: Tile.Construction.Passes.Fan.LowerPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadSegments (ptPos_injective)

open Tile.Construction.Prefix.PolylineAdjacency

theorem lower_goodSegments : GoodSegments lowerSegments := by decide +kernel

theorem lower_flatMap_head :
    (lowerSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem lower_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem lowerPoints_eq_segments :
    lowerPoints true 31 = [((31,8,4) : Pt)] ++
      lowerSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners true 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem lower_chain : Chain (lowerPoints true 31) := by
  let ys := lowerSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ lower_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from lower_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact lower_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [lowerPoints_eq_segments] using hc

theorem lower_segment_nodup :
    ∀ ab ∈ lowerSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem lower_segment_pairwise :
    lowerSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : lowerSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem lower_first_fresh :
    ∀ ab ∈ lowerSegments,
      ((31,8,4) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem lowerPoints_nodup : (lowerPoints true 31).Nodup := by
  rw [lowerPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ lowerSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (lowerSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (lower_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨lower_segment_nodup, lower_segment_pairwise⟩⟩)

theorem lower_point_x_ge (q : Pt) (hq : q ∈ lowerPoints true 31) :
    30 ≤ q.1 := by
  rw [lowerPoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ lowerSegments, ∀ q ∈
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem lowerPosition_injective
    (i j : Fin (lowerPoints true 31).length)
    (h : lowerPosition i = lowerPosition j) : i = j := by
  have hp : point (lowerPoints true 31) i = point (lowerPoints true 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff lowerPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem lower_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints true 31 := by
  rw [lowerPoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ lowerSegments,
        ((31,8,5) : Pt) ∉
          Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem lower_reverse (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    toward (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) = (lowerDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) (lowerNext i hi))
      (point (lowerPoints true 31) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))).opposite at hrev
  simpa only [lowerDirection, toward_eq] using hrev

theorem lower_neighbor (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    nbr (lowerPosition i) (lowerDirection i hi) =
      lowerPosition (lowerNext i hi) := by
  have hlink := chain_indexed (lowerPoints true 31) lower_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (lowerPosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) (lowerNext i hi))) =
    lowerPosition (lowerNext i hi) at hg
  simpa only [lowerDirection, toward_eq] using hg

theorem lower_next_vacant (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerPosition (lowerNext i hi) ∉ lowerOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [lowerPosition] using hparent)
    exact lower_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints true 31).length := by omega
    have hpos : lowerPosition ⟨j,hjb⟩ = lowerPosition (lowerNext i hi) := by
      simpa only [lowerPositionNat, dif_pos hjb] using he
    have hidx := lowerPosition_injective ⟨j,hjb⟩ (lowerNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [lowerNext, Fin.val_mk] at hv
    omega

theorem lower_prior_neighbor (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) = lowerPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints true 31).length := by
      dsimp [j]
      omega
    have hnext : lowerNext j hj = i := Fin.ext (by dsimp [lowerNext,j]; omega)
    have hprior : prior (lowerPoints true 31) (31,8,5) i =
        point (lowerPoints true 31) j := by
      simp [prior,hz,j]
    have hrev := lower_reverse j hj
    rw [hnext] at hrev
    have hstep := lower_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (lowerPosition j) (lowerDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [lowerPriorPosition,hz,j] using hback

theorem lower_prior_occupied (i : Fin (lowerPoints true 31).length) :
    nbr (lowerPosition i)
      (toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i)) ∈ lowerOccupied i := by
  rw [lower_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [lowerPriorPosition,hz,lowerOccupied]
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : lowerPosition j ∈
        (Finset.range i.val).image lowerPositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [lowerPositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [lowerPriorPosition,hz,j] using hmem)

theorem lower_forward_ne_prior (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerDirection i hi ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
  intro he
  have hnext := lower_neighbor i hi
  have hprev := lower_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : lowerPosition (lowerNext i hi) = pos 31 8 5 := by
      simpa [lowerPriorPosition,hz] using hprev
    exact lower_parent_fresh (by
      have hpt : point (lowerPoints true 31) (lowerNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [lowerPosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (lowerNext i hi).isLt)
  · let j : Fin (lowerPoints true 31).length := ⟨i.val - 1, by omega⟩
    have heq : lowerPosition (lowerNext i hi) = lowerPosition j := by
      simpa [lowerPriorPosition,hz,j] using hprev
    have hidx := lowerPosition_injective (lowerNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [lowerNext,j] at hv
    omega

end Tile.Construction.Passes.Fan.LowerPolyline



end

-- source: Tile.Construction.Passes.Fan.MiddlePolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadSegments (ptPos_injective)

open Tile.Construction.Prefix.PolylineAdjacency

theorem middle_goodSegments : GoodSegments middleSegments := by decide +kernel

theorem middle_flatMap_head :
    (middleSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((31,9,4) : Pt) := by decide +kernel

theorem middle_first_link : Link ((31,8,4) : Pt) ((31,9,4) : Pt) := by decide +kernel

theorem middlePoints_eq_segments :
    lowerPoints false 31 = [((31,8,4) : Pt)] ++
      middleSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [lowerPoints]
  change polyline (lowerCorners false 31) = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

theorem middle_chain : Chain (lowerPoints false 31) := by
  let ys := middleSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ middle_goodSegments
  have hjoin : ∀ q r, ([((31,8,4) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((31,8,4) : Pt) := by simpa using hq.symm
    have hr' : r = ((31,9,4) : Pt) := by
      rw [show ys.head? = some ((31,9,4) : Pt) from middle_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact middle_first_link
  have hc := chain_append [((31,8,4) : Pt)] ys (by trivial) hys hjoin
  simpa only [middlePoints_eq_segments] using hc

theorem middle_segment_nodup :
    ∀ ab ∈ middleSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide +kernel

theorem middle_segment_pairwise :
    middleSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : middleSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide +kernel
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem middle_first_fresh :
    ∀ ab ∈ middleSegments,
      ((31,8,4) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide +kernel

theorem middlePoints_nodup : (lowerPoints false 31).Nodup := by
  rw [middlePoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((31,8,4) : Pt) ∉ middleSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (middleSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (middle_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨middle_segment_nodup, middle_segment_pairwise⟩⟩)

theorem middle_point_x_ge (q : Pt) (hq : q ∈ lowerPoints false 31) :
    30 ≤ q.1 := by
  rw [middlePoints_eq_segments] at hq
  rcases List.mem_append.mp hq with hfirst | hseg
  · simp at hfirst
    simp [hfirst]
  · obtain ⟨ab,hab,hmem⟩ := List.mem_flatMap.mp hseg
    have hb : ∀ ab ∈ middleSegments, ∀ q ∈
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        30 ≤ q.1 := by decide +kernel
    exact hb ab hab q hmem

theorem middlePosition_injective
    (i j : Fin (lowerPoints false 31).length)
    (h : middlePosition i = middlePosition j) : i = j := by
  have hp : point (lowerPoints false 31) i = point (lowerPoints false 31) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff middlePoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem middle_parent_fresh :
    ((31,8,5) : Pt) ∉ lowerPoints false 31 := by
  rw [middlePoints_eq_segments]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap,
    List.mem_nil_iff, or_false, not_or]
  constructor
  · decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ middleSegments,
        ((31,8,5) : Pt) ∉
          Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by decide +kernel
    exact (hfresh ab hab) hseg

theorem middle_reverse (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    toward (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) = (middleDirection i hi).opposite := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) (middleNext i hi))
      (point (lowerPoints false 31) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))).opposite at hrev
  simpa only [middleDirection, toward_eq] using hrev

theorem middle_neighbor (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    nbr (middlePosition i) (middleDirection i hi) =
      middlePosition (middleNext i hi) := by
  have hlink := chain_indexed (lowerPoints false 31) middle_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (middlePosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) (middleNext i hi))) =
    middlePosition (middleNext i hi) at hg
  simpa only [middleDirection, toward_eq] using hg

theorem middle_next_vacant (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middlePosition (middleNext i hi) ∉ middleOccupied i := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
      ptPos_injective (by simpa only [middlePosition] using hparent)
    exact middle_parent_fresh (by
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (lowerPoints false 31).length := by omega
    have hpos : middlePosition ⟨j,hjb⟩ = middlePosition (middleNext i hi) := by
      simpa only [middlePositionNat, dif_pos hjb] using he
    have hidx := middlePosition_injective ⟨j,hjb⟩ (middleNext i hi) hpos
    have hv := congrArg Fin.val hidx
    simp only [middleNext, Fin.val_mk] at hv
    omega

theorem middle_prior_neighbor (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) = middlePriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (lowerPoints false 31).length := by
      dsimp [j]
      omega
    have hnext : middleNext j hj = i := Fin.ext (by dsimp [middleNext,j]; omega)
    have hprior : prior (lowerPoints false 31) (31,8,5) i =
        point (lowerPoints false 31) j := by
      simp [prior,hz,j]
    have hrev := middle_reverse j hj
    rw [hnext] at hrev
    have hstep := middle_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (middlePosition j) (middleDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [middlePriorPosition,hz,j] using hback

theorem middle_prior_occupied (i : Fin (lowerPoints false 31).length) :
    nbr (middlePosition i)
      (toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i)) ∈ middleOccupied i := by
  rw [middle_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [middlePriorPosition,hz,middleOccupied]
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : middlePosition j ∈
        (Finset.range i.val).image middlePositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [middlePositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [middlePriorPosition,hz,j] using hmem)

theorem middle_forward_ne_prior (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleDirection i hi ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
  intro he
  have hnext := middle_neighbor i hi
  have hprev := middle_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : middlePosition (middleNext i hi) = pos 31 8 5 := by
      simpa [middlePriorPosition,hz] using hprev
    exact middle_parent_fresh (by
      have hpt : point (lowerPoints false 31) (middleNext i hi) = ((31,8,5) : Pt) :=
        ptPos_injective (by simpa only [middlePosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (middleNext i hi).isLt)
  · let j : Fin (lowerPoints false 31).length := ⟨i.val - 1, by omega⟩
    have heq : middlePosition (middleNext i hi) = middlePosition j := by
      simpa [middlePriorPosition,hz,j] using hprev
    have hidx := middlePosition_injective (middleNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [middleNext,j] at hv
    omega

end Tile.Construction.Passes.Fan.MiddlePolyline



end

-- source: Tile.Construction.Passes.Fan.HeadLocal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadLocal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadFibre

theorem forkBay_some_point (q : Pt) (k : Bay)
    (h : forkBay (-1) q = some k) :
    q = (-1,18,-1) ∨ q = (-1,18,-22) ∨ q = (-1,18,-43) := by
  unfold forkBay at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- The only fork indices in the head source are 49, 92, and the terminal
135. Thus every live nonfork edge uses the serial tile without a gate override. -/
theorem head_fork_none (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    forkBay (-1) (point (headPoints (-1)) i) = none := by
  cases hb : forkBay (-1) (point (headPoints (-1)) i) with
  | none => rfl
  | some k =>
    rcases forkBay_some_point _ k hb with hpoint | hpoint | hpoint
    · have heq : i = bayForkIndex 0 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 0).1]
      exact False.elim (hfork.1 (by simpa [bayForkIndex,bayForkNat] using congrArg Fin.val heq))
    · have heq : i = bayForkIndex 1 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 1).1]
      exact False.elim (hfork.2 (by simpa [bayForkIndex,bayForkNat] using congrArg Fin.val heq))
    · have heq : i = bayForkIndex 2 := by
        apply headPosition_injective
        simp [headPosition,hpoint,(bay_source_point 2).1]
      have hv := congrArg Fin.val heq
      simp [bayForkIndex,bayForkNat] at hv
      have hlen := headPoints_length
      omega

/-- The incoming source face points to the entry parent at index zero and
to the preceding head cell thereafter. -/
theorem head_prior_neighbor (i : Fin (headPoints (-1)).length) :
    nbr (headPosition i)
      (toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i)) = headPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by rw [headPoints_length]; decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (headPoints (-1)).length := by
      dsimp [j]
      omega
    have hnext : headNext j hj = i := Fin.ext (by dsimp [headNext,j]; omega)
    have hprior : prior (headPoints (-1)) (-1,8,5) i =
        point (headPoints (-1)) j := by
      simp [prior,hz,j]
    have hrev := head_reverse j hj
    rw [hnext] at hrev
    have hstep := head_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (headPosition j) (headDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [headPriorPosition,hz,j] using hback

theorem head_prior_occupied (i : Fin (headPoints (-1)).length) :
    nbr (headPosition i)
      (toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i)) ∈ headOccupied i := by
  rw [head_prior_neighbor]
  by_cases hz : i.val = 0
  · simp [headPriorPosition,hz,headOccupied]
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have hj : j.val < i.val := by dsimp [j]; omega
    have hmem : headPosition j ∈
        (Finset.range i.val).image headPositionNat := by
      apply Finset.mem_image.mpr
      refine ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
      simp [headPositionNat,j.isLt]
    exact Finset.mem_insert_of_mem (by simpa [headPriorPosition,hz,j] using hmem)

/-- A head edge cannot reverse into its predecessor: that would revisit a
cell of the source polyline, contrary to its waypoint-segment no-repeat proof. -/
theorem head_forward_ne_prior (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    headDirection i hi ≠
      toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
  intro he
  have hnext := head_neighbor i hi
  have hprev := head_prior_neighbor i
  rw [← he] at hprev
  rw [hnext] at hprev
  by_cases hz : i.val = 0
  · have hparent : headPosition (headNext i hi) = pos (-1) 8 5 := by
      simpa [headPriorPosition,hz] using hprev
    exact head_parent_fresh (by
      have hpt : point (headPoints (-1)) (headNext i hi) = ((-1,8,5) : Pt) :=
        ptPos_injective (by simpa only [headPosition] using hparent)
      rw [← hpt]
      exact List.getElem_mem (headNext i hi).isLt)
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have heq : headPosition (headNext i hi) = headPosition j := by
      simpa [headPriorPosition,hz,j] using hprev
    have hidx := headPosition_injective (headNext i hi) j heq
    have hv := congrArg Fin.val hidx
    dsimp [headNext,j] at hv
    omega

end Tile.Construction.Passes.Fan.HeadLocal



end

-- source: Tile.Construction.Passes.Fan.ReleaseLowerHandoff
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseLowerHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Passes.Fan.ReleaseHandoff

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Driver

theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

theorem lowerSecond_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerIndex1) ym =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

theorem lower_role_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r ym = some (.route p (.lowerEdge true 0))) :
    q = p ∧ r = .lowerFirst lowerIndex1 := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance)) j 0 ym
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = lowerIndex0 := Fin.ext hself
        subst j
        have hbad : roleTile p (.lowerFirst lowerIndex0) ym =
            (some (.route p (.lowerEdge true 0))) := hface
        have hno : roleTile p (.lowerFirst lowerIndex0) ym ≠
            (some (.route p (.lowerEdge true 0))) := by
          cases p <;> decide +kernel
        exact False.elim (hno hbad)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
        (by simp) (by intro n; simp [hqp])
        (by intro d g hf; cases hf; simp) ym
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none j
      (.route p (.lowerEdge true 0)) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) ym
    simpa [roleTile,headTile,ym,zp] using h hface
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

theorem lowerEdge0_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
  have hr : routeRoleFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := lower_role_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerFirst lowerIndex1),
        lowerSecond_receiver p⟩
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute ym p (.lowerEdge true 0) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q ym = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

theorem lowerFirst_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerIndex0) yp =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

theorem lowerFirst_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerIndex0)) yp ↔
      t = roleTile p (.lowerFirst lowerIndex1) := by
  rw [mem_incomingTiles,lowerFirst_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t ym)
    (some (.route p (.lowerEdge true 0)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t ym = some (.route p (.lowerEdge true 0)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [lowerEdge0_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) := by
      rw [lowerEdge0_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true 0),hface,rfl,hpos _⟩

/-- The first lower source tile has exactly the second lower tile as its new
forward receiver; its return face points to the already placed release fork. -/
theorem lowerFirst_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) lowerStartOccupied
      ⟨(pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),yp,lowerSecond p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 4) yp = pos 31 9 4
    decide +kernel
  · change pos 31 9 4 ∉ lowerStartOccupied
    decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerFirst_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ lowerStartOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ yp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hzp (by decide +kernel))
      | (cases p <;> decide +kernel)

end Tile.Construction.Passes.Fan.ReleaseLowerHandoff



end

-- source: Tile.Construction.Passes.Fan.LowerFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.LowerPolyline

theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

/-- A lower private edge cannot be a head gate override. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.lowerEdge true k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.lowerEdge true k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- The serial lower route reverses every next-row edge. -/
theorem lower_receiver (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    roleTile p (.lowerFirst (lowerNext i hi)) (lowerDirection i hi).opposite =
      some (.route p (.lowerEdge true i.val)) :=
  -- The role tile is the serial tile by definition; the term is checked against the
  -- statement directly, so no `change` makes the unifier unfold the polyline.
  serial_next_receiver (lowerPoints true 31) (31,8,5)
    (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
    (some (xm,.west p .entrance)) i hi (lower_reverse i hi)

/-- Only the successor lower role receives a private lower edge. -/
theorem routeRole_lowerEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (hface : roleTile q r (lowerDirection i hi).opposite =
      some (.route p (.lowerEdge true i.val))) :
    q = p ∧ r = .lowerFirst (lowerNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (lowerDirection i hi).opposite hface
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none
      j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf)
      (lowerDirection i hi).opposite
    exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (lowerDirection i hi).opposite
    exact False.elim (h hface)
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance))
        j i.val (lowerDirection i hi).opposite
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (lowerPoints true 31) (31,8,5)
          (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
          (some (xm,.west p .entrance)) i hi (by simp) (lowerEdge_injective p) hface)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance))
        j (.route p (.lowerEdge true i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf; simp)
        (lowerDirection i hi).opposite
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (lowerDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private lower edge has exactly the next source lower tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_lowerEdge_fibre (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    canonicalFanFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) =
      {roleTile p (.lowerFirst (lowerNext i hi))} := by
  have hr : routeRoleFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) =
      {roleTile p (.lowerFirst (lowerNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerFirst (lowerNext i hi)),
        lower_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.lowerEdge true i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (lowerDirection i hi).opposite
      (some (.route p (.lowerEdge true i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (lowerDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.LowerFibre



end

-- source: Tile.Construction.Passes.Fan.MiddleFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem middleEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge false k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

/-- A lower private edge cannot be a head gate override. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.lowerEdge false k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.lowerEdge false k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- The serial lower route reverses every next-row edge. -/
theorem middle_receiver (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle (middleNext i hi)) (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val)) :=
  -- The role tile is the serial tile by definition; the term is checked against the
  -- statement directly, so no `change` makes the unifier unfold the polyline.
  serial_next_receiver (lowerPoints false 31) (31,8,5)
    (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
    (some (xm,.west p .entrance)) i hi (middle_reverse i hi)

/-- Only the successor lower role receives a private lower edge. -/
theorem routeRole_lowerEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (hface : roleTile q r (middleDirection i hi).opposite =
      some (.route p (.lowerEdge false i.val))) :
    q = p ∧ r = .lowerMiddle (middleNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (middleDirection i hi).opposite hface
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none
      j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf)
      (middleDirection i hi).opposite
    exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints false 31) (31,8,5)
        (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
        (some (xm,.west p .entrance))
        j i.val (middleDirection i hi).opposite
        (by simp) (middleEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerMiddle (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (lowerPoints false 31) (31,8,5)
          (.route p (.lowerStart false)) (fun n => .route p (.lowerEdge false n))
          (some (xm,.west p .entrance)) i hi (by simp) (middleEdge_injective p) hface)
    · have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
        (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
        (some (xm,.west q .entrance))
        j (.route p (.lowerEdge false i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf; simp)
        (middleDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge false i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (middleDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private lower edge has exactly the next source lower tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_middleEdge_fibre (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    canonicalFanFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
  have hr : routeRoleFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) =
      {roleTile p (.lowerMiddle (middleNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_lowerEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p
          (.lowerMiddle (middleNext i hi)),
        middle_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.lowerEdge false i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (middleDirection i hi).opposite
      (some (.route p (.lowerEdge false i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (middleDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.MiddleFibre



end

-- source: Tile.Construction.Passes.Fan.HeadSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadFibre

open Tile.Construction.Passes.Fan.HeadLocal

theorem headTile_nonfork (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    roleTile p (.head i) =
      serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
        (fun k => .route p (.headEdge k)) none i := by
  funext d
  change headTile p (-1) i d = _
  simp only [headTile]
  by_cases hd : d = zp
  · simp [hd, head_fork_none i hi hfork]
  · simp [hd]

/-- A nonfork source head tile exposes its next private edge on the forward
face; the incoming face cannot overwrite it because the polyline has no
revisited cell. -/
theorem head_outgoing (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    roleTile p (.head i) (headDirection i hi) =
      some (.route p (.headEdge i.val)) := by
  rw [headTile_nonfork p i hi hfork]
  have hne : toward (point (headPoints (-1)) i)
      (point (headPoints (-1)) ⟨i.val + 1,hi⟩) ≠
      toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
    simpa only [headDirection,headNext] using head_forward_ne_prior i hi
  simp [serialTile, headDirection, headNext, hne, hi]

/-- On a nonfork head tile, any nonforward face is blank or its neighbour
has already been placed in the source head prefix. -/
theorem head_other_guard (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92)
    (d : Direction 3) (hd : d ≠ headDirection i hi) :
    nbr (headPosition i) d ∈ headOccupied i ∨
      roleTile p (.head i) d = none := by
  by_cases hprior : d = toward (point (headPoints (-1)) i)
      (prior (headPoints (-1)) (-1,8,5) i)
  · left
    simpa only [hprior] using head_prior_occupied i
  · right
    rw [headTile_nonfork p i hi hfork]
    have hforward : d ≠ toward (point (headPoints (-1)) i)
        (point (headPoints (-1)) (headNext i hi)) := by
      simpa only [headDirection] using hd
    simp only [headNext] at hforward
    simp [serialTile, hprior, hi, hforward, headNext]

/-- Physical receiver membership for the private head edge transports the
canonical singleton fibre through the actual glue and stock equations. -/
theorem mem_head_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.head i)) (headDirection i hi) ↔
      t = roleTile p (.head (headNext i hi)) := by
  rw [mem_incomingTiles, head_outgoing p i hi hfork]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (headDirection i hi).opposite)
    (some (.route p (.headEdge i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (headDirection i hi).opposite =
        some (.route p (.headEdge i.val)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (headDirection i hi).opposite
        (some (.route p (.headEdge i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_headEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (headDirection i hi).opposite
        (some (.route p (.headEdge i.val))) := by
      rw [canonical_headEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.headEdge i.val),hface,rfl,hpos _⟩

/-- Every internal edge before a fork satisfies the exact indexed
single-receiver contract over the source prefix. -/
theorem head_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hfork : i.val ≠ 49 ∧ i.val ≠ 92) :
    LocalStepOK S (canonicalIndex S.tileSet) (headOccupied i)
      ⟨headMove p i, headDirection i hi, headMove p (headNext i hi)⟩ := by
  refine ⟨head_neighbor i hi, head_next_vacant i hi, ?_, ?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_head_receivers_iff S hstock hpos p i hi hfork t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases head_other_guard p i hi hfork d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.HeadSteps



end

-- source: Tile.Construction.Passes.Fan.LowerSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerFibre

theorem lower_outgoing (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    roleTile p (.lowerFirst i) (lowerDirection i hi) =
      some (.route p (.lowerEdge true i.val)) := by
  have hne : toward (point (lowerPoints true 31) i)
      (point (lowerPoints true 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints true 31) i)
        (prior (lowerPoints true 31) (31,8,5) i) := by
    simpa only [lowerDirection,lowerNext] using lower_forward_ne_prior i hi
  simp [roleTile,serialTile,lowerDirection,lowerNext,hne,hi]

theorem lower_other_guard (p : Parity)
    (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (d : Direction 3) (hd : d ≠ lowerDirection i hi) :
    nbr (lowerPosition i) d ∈ lowerOccupied i ∨
      roleTile p (.lowerFirst i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints true 31) i)
      (prior (lowerPoints true 31) (31,8,5) i)
  · left
    simpa only [hprior] using lower_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints true 31) i)
        (point (lowerPoints true 31) (lowerNext i hi)) := by
      simpa only [lowerDirection] using hd
    simp only [lowerNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,lowerNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst i)) (lowerDirection i hi) ↔
      t = roleTile p (.lowerFirst (lowerNext i hi)) := by
  rw [mem_incomingTiles,lower_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (lowerDirection i hi).opposite)
    (some (.route p (.lowerEdge true i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (lowerDirection i hi).opposite =
        some (.route p (.lowerEdge true i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_lowerEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (lowerDirection i hi).opposite
        (some (.route p (.lowerEdge true i.val))) := by
      rw [canonical_lowerEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true i.val),hface,rfl,hpos _⟩

theorem lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (lowerOccupied i)
      ⟨lowerMove p i,lowerDirection i hi,lowerMove p (lowerNext i hi)⟩ := by
  refine ⟨lower_neighbor i hi,lower_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases lower_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem lowerOccupied_succ (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    lowerOccupied (lowerNext i hi) =
      insert (lowerPosition i) (lowerOccupied i) := by
  simp only [lowerOccupied,lowerNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : lowerPositionNat i.val = lowerPosition i := by
    simp only [lowerPositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

theorem lowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints true 31).length) :
    lowerMoveNat p k = lowerMove p ⟨k,hk⟩ := by
  simp [lowerMoveNat,hk]

end Tile.Construction.Passes.Fan.LowerSteps



end

-- source: Tile.Construction.Passes.Fan.MiddleSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleFibre

theorem middle_outgoing (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    roleTile p (.lowerMiddle i) (middleDirection i hi) =
      some (.route p (.lowerEdge false i.val)) := by
  have hne : toward (point (lowerPoints false 31) i)
      (point (lowerPoints false 31) ⟨i.val + 1,hi⟩) ≠
      toward (point (lowerPoints false 31) i)
        (prior (lowerPoints false 31) (31,8,5) i) := by
    simpa only [middleDirection,middleNext] using middle_forward_ne_prior i hi
  simp [roleTile,serialTile,middleDirection,middleNext,hne,hi]

theorem middle_other_guard (p : Parity)
    (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (d : Direction 3) (hd : d ≠ middleDirection i hi) :
    nbr (middlePosition i) d ∈ middleOccupied i ∨
      roleTile p (.lowerMiddle i) d = none := by
  by_cases hprior : d = toward (point (lowerPoints false 31) i)
      (prior (lowerPoints false 31) (31,8,5) i)
  · left
    simpa only [hprior] using middle_prior_occupied i
  · right
    have hforward : d ≠ toward (point (lowerPoints false 31) i)
        (point (lowerPoints false 31) (middleNext i hi)) := by
      simpa only [middleDirection] using hd
    simp only [middleNext] at hforward
    simp [roleTile,serialTile,hprior,hi,hforward,middleNext]

theorem mem_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle i)) (middleDirection i hi) ↔
      t = roleTile p (.lowerMiddle (middleNext i hi)) := by
  rw [mem_incomingTiles,middle_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (middleDirection i hi).opposite)
    (some (.route p (.lowerEdge false i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (middleDirection i hi).opposite =
        some (.route p (.lowerEdge false i.val)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_middleEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (middleDirection i hi).opposite
        (some (.route p (.lowerEdge false i.val))) := by
      rw [canonical_middleEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge false i.val),hface,rfl,hpos _⟩

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied i)
      ⟨middleLowerMove p i,middleDirection i hi,middleLowerMove p (middleNext i hi)⟩ := by
  refine ⟨middle_neighbor i hi,middle_next_vacant i hi,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_lower_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middle_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem middleOccupied_succ (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    middleOccupied (middleNext i hi) =
      insert (middlePosition i) (middleOccupied i) := by
  simp only [middleOccupied,middleNext,Fin.val_mk,Finset.range_add_one,
    Finset.image_insert]
  have he : middlePositionNat i.val = middlePosition i := by
    simp only [middlePositionNat,dif_pos i.isLt]
  rw [he]
  simp only [Finset.insert_comm]

theorem middleLowerMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (lowerPoints false 31).length) :
    middleLowerMoveNat p k = middleLowerMove p ⟨k,hk⟩ := by
  simp [middleLowerMoveNat,hk]

end Tile.Construction.Passes.Fan.MiddleSteps



end

-- source: Tile.Construction.Passes.Fan.HeadRanges
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRanges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadSteps

theorem headMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (headPoints (-1)).length) :
    headMoveNat p k = headMove p ⟨k,hk⟩ := by
  simp [headMoveNat,hk]

theorem headOccupiedNat_succ (k : Nat) :
    headOccupiedNat (k+1) = insert (headPositionNat k) (headOccupiedNat k) := by
  simp only [headOccupiedNat,Finset.range_add_one,Finset.image_insert]
  simp only [Finset.insert_comm]

/-- A bounded head range is a route when it excludes the two continuing
forks. The occupied set contains the entry parent and every earlier head
cell, including the preceding fork when the range begins at a later bay. -/
theorem head_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (lo hi n k : Nat)
    (hk : k < (headPoints (-1)).length)
    (hlo : lo ≤ k) (hbound : k + n ≤ hi)
    (hhi : hi ≤ (headPoints (-1)).length)
    (hskip : ∀ j, lo ≤ j → j + 1 < hi → j ≠ 49 ∧ j ≠ 92) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat k)
      ((List.range' k n).map (headMoveNat p)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (headOccupiedNat k)
        ⟨headMoveNat p k,out,headMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (headPoints (-1)).length := by omega
        have hj : k+1 < hi := by omega
        refine ⟨headDirection ⟨k,hk⟩ hk1, ?_⟩
        have hstep := head_localStep S hstock hpos p ⟨k,hk⟩ hk1
          (hskip k hlo hj)
        simpa only [headMoveNat_eq p k hk,
          headMoveNat_eq p (k+1) hk1, headNext,
          headOccupiedNat,headOccupied] using hstep
      · have hk1 : k+1 < (headPoints (-1)).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        rw [headMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (headPosition ⟨k,hk⟩) (headOccupiedNat k)) _
        have heq : headPositionNat k = headPosition ⟨k,hk⟩ := by
          simp [headPositionNat,hk]
        rw [← heq, ← headOccupiedNat_succ]
        simpa only [List.range'_succ,List.map_cons] using h

/-- The first bay runs from source index zero through the F0 sentinel. -/
theorem headA_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 0)
      ((List.range' 0 50).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 0 50 50 0 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j _ hj; omega)

/-- The second bay begins after F0 and ends at the F1 sentinel. -/
theorem headB_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 50)
      ((List.range' 50 43).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 50 93 43 50 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j hj hj'; omega)

/-- The third bay begins after F1 and ends at terminal F3. -/
theorem headC_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) (headOccupiedNat 93)
      ((List.range' 93 43).map (headMoveNat p)) := by
  exact head_range_route S hstock hpos p 93 136 43 93 (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by intro j hj _; omega)

end Tile.Construction.Passes.Fan.HeadRanges



end

-- source: Tile.Construction.Passes.Fan.LowerWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem lowerLast_position : lowerPosition lowerLast = pos 30 8 5 := by decide +kernel

theorem lowerLast_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerLast) xm = some (.west p .entrance) := by
  cases p <;> decide +kernel

theorem lowerLast_next (p : Parity) :
    nbr (lowerPosition lowerLast) xm = (westMove p 0).1 := by
  rw [lowerLast_position]
  change nbr (pos 30 8 5) xm = pos 29 8 5
  decide +kernel

theorem lowerLast_next_fresh (p : Parity) :
    (westMove p 0).1 ∉ lowerOccupied lowerLast := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hbad : pos 29 8 5 = pos 31 8 5 := by
      simpa [westMove] using hparent
    exact (by decide +kernel : pos 29 8 5 ≠ pos 31 8 5) hbad
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlen : j < (lowerPoints true 31).length := by
      have hlt : j < lowerLast.val := Finset.mem_range.mp hj
      have hl := lowerLast.isLt
      omega
    have hpt : (point (lowerPoints true 31) ⟨j,hjlen⟩).1 ≥ 30 :=
      lower_point_x_ge _ (List.getElem_mem hjlen)
    have hx := congrFun he 0
    simp [westMove,lowerPositionNat,hjlen,lowerPosition,pos] at hx
    omega

theorem lowerLast_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerLast)) xm ↔
      t = westTile p 0 := by
  rw [mem_incomingTiles,lowerLast_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .entrance))) ↔ _
  have hf : canonicalFanFamily.fibre xp (some (.west p .entrance)) =
      {westTile p 0} := by
    simpa [westIncoming] using canonical_west_fibre p 0
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .entrance) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .entrance,hface,rfl,hpos _⟩

theorem lowerLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (lowerPosition lowerLast) d ∈ lowerOccupied lowerLast ∨
      roleTile p (.lowerFirst lowerLast) d = none := by
  by_cases hz : d = zm
  · left
    subst d
    have hprior : toward (point (lowerPoints true 31) lowerLast)
        (prior (lowerPoints true 31) (31,8,5) lowerLast) = zm := by decide +kernel
    simpa only [hprior] using lower_prior_occupied lowerLast
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hz rfl)
      | (cases p <;> decide +kernel)

theorem lowerLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (lowerOccupied lowerLast)
      ⟨lowerMove p lowerLast,xm,westMove p 0⟩ := by
  refine ⟨lowerLast_next p,lowerLast_next_fresh p,?_,?_⟩
  -- Expose the role tile syntactically: left as `(⟨lowerMove p lowerLast, ..⟩ :
  -- SingletonRow).current.2`
  -- the unifier unfolds `roleTile` instead, and with it the whole polyline.
  all_goals dsimp only [lowerMove, westMove]
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerLast_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases lowerLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.LowerWestJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint

theorem middleLast_position : middlePosition middleLast = pos 30 8 5 := by decide +kernel

theorem middleLast_outgoing (p : Parity) :
    roleTile p (.lowerMiddle middleLast) xm = some (.west p .entrance) := by
  cases p <;> decide +kernel

theorem middleLast_next (p : Parity) :
    nbr (middlePosition middleLast) xm = (westMove p 0).1 := by
  rw [middleLast_position]
  change nbr (pos 30 8 5) xm = pos 29 8 5
  decide +kernel

theorem middleLast_next_fresh (p : Parity) :
    (westMove p 0).1 ∉ middleOccupied middleLast := by
  intro hm
  rcases Finset.mem_insert.mp hm with hparent | hpast
  · have hbad : pos 29 8 5 = pos 31 8 5 := by
      simpa [westMove] using hparent
    exact (by decide +kernel : pos 29 8 5 ≠ pos 31 8 5) hbad
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hpast
    have hjlen : j < (lowerPoints false 31).length := by
      have hlt : j < middleLast.val := Finset.mem_range.mp hj
      have hl := middleLast.isLt
      omega
    have hpt : (point (lowerPoints false 31) ⟨j,hjlen⟩).1 ≥ 30 :=
      middle_point_x_ge _ (List.getElem_mem hjlen)
    have hx := congrFun he 0
    simp [westMove,middlePositionNat,hjlen,middlePosition,pos] at hx
    omega

theorem middleLast_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerMiddle middleLast)) xm ↔
      t = westTile p 0 := by
  rw [mem_incomingTiles,middleLast_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.west p .entrance))) ↔ _
  have hf : canonicalFanFamily.fibre xp (some (.west p .entrance)) =
      {westTile p 0} := by
    simpa [westIncoming] using canonical_west_fibre p 0
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.west p .entrance) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [hf] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.west p .entrance)) := by
      rw [hf]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.west p .entrance,hface,rfl,hpos _⟩

theorem middleLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (middlePosition middleLast) d ∈ middleOccupied middleLast ∨
      roleTile p (.lowerMiddle middleLast) d = none := by
  by_cases hz : d = zm
  · left
    subst d
    have hprior : toward (point (lowerPoints false 31) middleLast)
        (prior (lowerPoints false 31) (31,8,5) middleLast) = zm := by decide +kernel
    simpa only [hprior] using middle_prior_occupied middleLast
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hz rfl)
      | (cases p <;> decide +kernel)

theorem middleLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (middleOccupied middleLast)
      ⟨middleLowerMove p middleLast,xm,westMove p 0⟩ := by
  refine ⟨middleLast_next p,middleLast_next_fresh p,?_,?_⟩
  -- Expose the role tile syntactically: left as `(⟨middleLowerMove p middleLast, ..⟩ :
  -- SingletonRow).current.2`
  -- the unifier unfolds `roleTile` instead, and with it the whole polyline.
  all_goals dsimp only [middleLowerMove, westMove]
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (middleLast_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases middleLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.MiddleWestJoint



end

-- source: Tile.Construction.Passes.Fan.WestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem lowerAll_x_ge (q : Position 3) (hq : q ∈ lowerAllOccupied) :
    30 ≤ q 0 := by
  rcases Finset.mem_insert.mp hq with hlast | hrest
  · rw [hlast,lowerLast_position]
    decide
  · rcases Finset.mem_insert.mp hrest with hparent | hprior
    · rw [hparent]
      decide
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
      have hjlen : j < (lowerPoints true 31).length := by
        have hjlt : j < lowerLast.val := Finset.mem_range.mp hj
        have hl := lowerLast.isLt
        omega
      have hpt := lower_point_x_ge
        (point (lowerPoints true 31) ⟨j,hjlen⟩) (List.getElem_mem hjlen)
      rw [← he]
      simpa [lowerPositionNat,hjlen,lowerPosition,pos] using hpt

theorem westPosition_x_lt (i : Fin 30) : (westPosition i) 0 < 30 := by
  simp [westPosition,westMove,pos]
  omega

theorem westPosition_inj : Function.Injective westPosition := by
  intro i j h
  exact west_position_injective 31 (by simpa [westPosition,westMove] using h)

theorem westPosition_next (i : Fin 30) (hi : i.val+1 < 30) :
    nbr (westPosition i) xm = westPosition ⟨i.val+1,hi⟩ := by
  simpa [westPosition,westMove] using west_position_next 31 i hi

theorem west_next_fresh (i : Fin 30) (hi : i.val+1 < 30) :
    westPosition ⟨i.val+1,hi⟩ ∉ westOccupied i := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := lowerAll_x_ge _ hlower
    have hx' := westPosition_x_lt ⟨i.val+1,hi⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hpos : westPosition ⟨j,hjlen⟩ = westPosition ⟨i.val+1,hi⟩ := by
      simpa [westPositionNat,hjlen] using he
    have heq := westPosition_inj hpos
    have hv := congrArg Fin.val heq
    simp only [Fin.val_mk] at hv
    omega

theorem west_prev_occupied (i : Fin 30) :
    nbr (westPosition i) xp ∈ westOccupied i := by
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have hparent : nbr (westPosition 0) xp = lowerPosition lowerLast := by
      rw [lowerLast_position]
      decide
    rw [hparent]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · let j : Fin 30 := ⟨i.val-1,by omega⟩
    have hjlt : j.val < i.val := by dsimp [j]; omega
    have hprev : nbr (westPosition i) xp = westPosition j := by
      have hjnext : j.val+1 < 30 := by dsimp [j]; omega
      have hstep := westPosition_next j hjnext
      have hidx : (⟨j.val+1,hjnext⟩ : Fin 30) = i := Fin.ext (by dsimp [j]; omega)
      rw [hidx] at hstep
      have hback := nbr_nbr_opposite (westPosition j) xm
      rw [hstep] at hback
      simpa [Direction.opposite,AxisSign.opposite,xm,xp] using hback
    rw [hprev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_range.mpr hjlt,?_⟩
    simp [westPositionNat,j.isLt]

theorem westOccupied_succ (i : Fin 30) (hi : i.val+1 < 30) :
    westOccupied ⟨i.val+1,hi⟩ = insert (westPosition i) (westOccupied i) := by
  simp only [westOccupied,Fin.val_mk,Finset.range_add_one,Finset.image_insert]
  have he : westPositionNat i.val = westPosition i := by
    simp [westPositionNat,i.isLt]
  rw [he]
  simp [Finset.union_comm,Finset.insert_union]

theorem west_localStep_source (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val+1 < 30) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied i)
      ⟨westMove p i,xm,westMove p ⟨i.val+1,hi⟩⟩ := by
  have hnext := west_next_fresh i hi
  have hprev := west_prev_occupied i
  have h := west_localStep S hstock hpos p i hi
    (westPosition i) (westOccupied i)
    (by simpa [westPosition_next i hi] using hnext) hprev
  rw [westPosition_next i hi] at h
  simpa [westPosition,westMove] using h

end Tile.Construction.Passes.Fan.WestRoute



end

-- source: Tile.Construction.Passes.Fan.MiddleWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralWestJoint

theorem middleAll_x_ge (q : Position 3) (hq : q ∈ middleAllOccupied) :
    30 ≤ q 0 := by
  rcases Finset.mem_insert.mp hq with hlast | hrest
  · rw [hlast,middleLast_position]
    decide
  · rcases Finset.mem_insert.mp hrest with hparent | hprior
    · rw [hparent]
      decide
    · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hprior
      have hjlen : j < (lowerPoints false 31).length := by
        have hjlt : j < middleLast.val := Finset.mem_range.mp hj
        have hl := middleLast.isLt
        omega
      have hpt := middle_point_x_ge
        (point (lowerPoints false 31) ⟨j,hjlen⟩) (List.getElem_mem hjlen)
      rw [← he]
      simpa [middlePositionNat,hjlen,middlePosition,pos] using hpt

theorem westPosition_x_lt (i : Fin 30) : (westPosition i) 0 < 30 := by
  simp [westPosition,westMove,pos]
  omega

theorem westPosition_inj : Function.Injective westPosition := by
  intro i j h
  exact west_position_injective 31 (by simpa [westPosition,westMove] using h)

theorem westPosition_next (i : Fin 30) (hi : i.val+1 < 30) :
    nbr (westPosition i) xm = westPosition ⟨i.val+1,hi⟩ := by
  simpa [westPosition,westMove] using west_position_next 31 i hi

theorem west_next_fresh (i : Fin 30) (hi : i.val+1 < 30) :
    westPosition ⟨i.val+1,hi⟩ ∉ westOccupied i := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hx' := westPosition_x_lt ⟨i.val+1,hi⟩
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < i.val := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hpos : westPosition ⟨j,hjlen⟩ = westPosition ⟨i.val+1,hi⟩ := by
      simpa [westPositionNat,hjlen] using he
    have heq := westPosition_inj hpos
    have hv := congrArg Fin.val heq
    simp only [Fin.val_mk] at hv
    omega

theorem west_prev_occupied (i : Fin 30) :
    nbr (westPosition i) xp ∈ westOccupied i := by
  by_cases hz : i.val = 0
  · have hi0 : i = 0 := Fin.ext hz
    subst i
    have hparent : nbr (westPosition 0) xp = middlePosition middleLast := by
      rw [middleLast_position]
      decide
    rw [hparent]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · let j : Fin 30 := ⟨i.val-1,by omega⟩
    have hjlt : j.val < i.val := by dsimp [j]; omega
    have hprev : nbr (westPosition i) xp = westPosition j := by
      have hjnext : j.val+1 < 30 := by dsimp [j]; omega
      have hstep := westPosition_next j hjnext
      have hidx : (⟨j.val+1,hjnext⟩ : Fin 30) = i := Fin.ext (by dsimp [j]; omega)
      rw [hidx] at hstep
      have hback := nbr_nbr_opposite (westPosition j) xm
      rw [hstep] at hback
      simpa [Direction.opposite,AxisSign.opposite,xm,xp] using hback
    rw [hprev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j.val,Finset.mem_range.mpr hjlt,?_⟩
    simp [westPositionNat,j.isLt]

theorem westOccupied_succ (i : Fin 30) (hi : i.val+1 < 30) :
    westOccupied ⟨i.val+1,hi⟩ = insert (westPosition i) (westOccupied i) := by
  simp only [westOccupied,Fin.val_mk,Finset.range_add_one,Finset.image_insert]
  have he : westPositionNat i.val = westPosition i := by
    simp [westPositionNat,i.isLt]
  rw [he]
  simp [Finset.union_comm,Finset.insert_union]

theorem west_localStep_source (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin 30) (hi : i.val+1 < 30) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied i)
      ⟨westMove p i,xm,westMove p ⟨i.val+1,hi⟩⟩ := by
  have hnext := west_next_fresh i hi
  have hprev := west_prev_occupied i
  have h := west_localStep S hstock hpos p i hi
    (westPosition i) (westOccupied i)
    (by simpa [westPosition_next i hi] using hnext) hprev
  rw [westPosition_next i hi] at h
  simpa [westPosition,westMove] using h

end Tile.Construction.Passes.Fan.MiddleWestRoute



end

-- source: Tile.Construction.Passes.Fan.WestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.WestRoute

theorem westLast_next (p : Parity) :
    nbr (westPosition 29) xm = (middleMove p).1 := by
  change nbr (pos 0 8 5) xm = pos (-1) 8 5
  decide

theorem westLast_next_fresh (p : Parity) :
    (middleMove p).1 ∉ westOccupied 29 := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := lowerAll_x_ge _ hlower
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    rw [hmid] at hx
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < 29 := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hx : 0 ≤ (westPosition ⟨j,hjlen⟩) 0 := by
      simp [westPosition,westMove,pos]
      omega
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    have hx' := congrFun he 0
    simp [westPositionNat,hjlen] at hx'
    omega

theorem westLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (westPosition 29) d ∈ westOccupied 29 ∨
      westTile p 29 d = none := by
  by_cases hp : d = xp
  · left
    subst d
    exact west_prev_occupied 29
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hp rfl)
      | (cases p <;> decide)

theorem westLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied 29)
      ⟨westMove p 29,xm,middleMove p⟩ := by
  refine ⟨westLast_next p,westLast_next_fresh p,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_arrive_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases westLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.WestForkJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleWestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralWestJoint

open Tile.Construction.Passes.Fan.MiddleWestRoute

theorem westLast_next (p : Parity) :
    nbr (westPosition 29) xm = (middleMove p).1 := by
  change nbr (pos 0 8 5) xm = pos (-1) 8 5
  decide

theorem westLast_next_fresh (p : Parity) :
    (middleMove p).1 ∉ westOccupied 29 := by
  intro hm
  rcases Finset.mem_union.mp hm with hlower | hwest
  · have hx := middleAll_x_ge _ hlower
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    rw [hmid] at hx
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hwest
    have hjlt : j < 29 := Finset.mem_range.mp hj
    have hjlen : j < 30 := by omega
    have hx : 0 ≤ (westPosition ⟨j,hjlen⟩) 0 := by
      simp [westPosition,westMove,pos]
      omega
    have hmid : (middleMove p).1 0 = -1 := by simp [middleMove,pos]
    have hx' := congrFun he 0
    simp [westPositionNat,hjlen] at hx'
    omega

theorem westLast_other_guard (p : Parity) (d : Direction 3)
    (hd : d ≠ xm) :
    nbr (westPosition 29) d ∈ westOccupied 29 ∨
      westTile p 29 d = none := by
  by_cases hp : d = xp
  · left
    subst d
    exact west_prev_occupied 29
  · right
    fin_cases d <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hp rfl)
      | (cases p <;> decide)

theorem westLast_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) (westOccupied 29)
      ⟨westMove p 29,xm,middleMove p⟩ := by
  refine ⟨westLast_next p,westLast_next_fresh p,?_,?_⟩
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_arrive_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases westLast_other_guard p d hd with hocc | hblank
    · exact Or.inl hocc
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

end Tile.Construction.Passes.Fan.MiddleWestForkJoint



end

-- source: Tile.Construction.Passes.Fan.LowerWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestRoute

open Tile.Construction.Passes.Fan.WestForkJoint

theorem westMoveNat_eq (p : Parity) (k : Nat) (hk : k < 30) :
    westMoveNat p k = westMove p ⟨k,hk⟩ := by
  simp [westMoveNat,hk]

theorem west_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat) (hk : k < 30)
    (hbound : k+n = 30) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (westOccupied ⟨k,hk⟩)
      ((List.range' k n).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk29 : k = 29 := by omega
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied 29) ⟨westMoveNat p 29,out,middleMove p⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (westMoveNat p 29).1 (westOccupied 29)) [middleMove p]
      exact ⟨⟨xm,by simpa [westMoveNat_eq p 29 (by omega)] using
        westLast_localStep S hstock hpos p⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied ⟨k,hk⟩)
        ⟨westMoveNat p k,out,westMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < 30 := by omega
        refine ⟨xm,?_⟩
        simpa only [westMoveNat_eq p k hk,westMoveNat_eq p (k+1) hk1]
          using west_localStep_source S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < 30 := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := westOccupied_succ ⟨k,hk⟩ hk1
        rw [westMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (westPosition ⟨k,hk⟩) (westOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem west_full_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) lowerAllOccupied
      ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  have h := west_suffix_route S hstock hpos p 30 0 (by omega) (by omega) (by omega)
  simpa [westOccupied,lowerAllOccupied] using h

theorem lower_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (lowerPoints true 31).length)
    (hbound : k+n = (lowerPoints true 31).length) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (lowerOccupied ⟨k,hk⟩)
      ((List.range' k n).map (lowerMoveNat p) ++
        (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hkLast : k = lowerLast.val := by
        have hl := lowerLast.isLt
        dsimp [lowerLast] at hl ⊢
        omega
      have hindex : (⟨k,hk⟩ : Fin (lowerPoints true 31).length) =
          lowerLast := Fin.ext hkLast
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (lowerOccupied ⟨lowerLast.val,hk⟩)
        ⟨lowerMoveNat p lowerLast.val,out,westMoveNat p 0⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerMoveNat p lowerLast.val).1
            (lowerOccupied ⟨lowerLast.val,hk⟩))
          ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p])
      constructor
      · refine ⟨xm,?_⟩
        simpa [hindex,lowerMoveNat_eq p lowerLast.val hk,
          westMoveNat_eq p 0 (by omega)] using
          lowerLast_localStep S hstock hpos p
      · have hroute := west_full_route S hstock hpos p
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerPosition lowerLast)
            (lowerOccupied lowerLast)) _ at hroute
        simpa [hindex,lowerMoveNat_eq p lowerLast.val hk,lowerMove,
          westMoveNat_eq p 0 (by omega)] using hroute
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (lowerOccupied ⟨k,hk⟩)
        ⟨lowerMoveNat p k,out,lowerMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (lowerPoints true 31).length := by omega
        refine ⟨lowerDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [lowerMoveNat_eq p k hk,lowerMoveNat_eq p (k+1) hk1,
          lowerNext] using lower_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (lowerPoints true 31).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := lowerOccupied_succ ⟨k,hk⟩ hk1
        rw [lowerMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (lowerPosition ⟨k,hk⟩) (lowerOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem lowerWestRoute_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      (lowerOccupied ⟨1,by decide +kernel⟩) (lowerWestRoute p) := by
  -- The polyline length is a closed fact checked once by the kernel; the suffix lemma is
  -- applied at the literal length, so elaboration never evaluates the polyline.
  have hL : (lowerPoints true 31).length = 141 := by decide +kernel
  have h := lower_suffix_route S hstock hpos p 140 1 (by rw [hL]; decide) (by rw [hL]) (by decide)
  have hr : lowerWestRoute p = (List.range' 1 140).map (lowerMoveNat p) ++
      (List.range' 0 30).map (westMoveNat p) ++ [middleMove p] := by
    simp only [lowerWestRoute, hL]
  rw [hr]
  exact h

end Tile.Construction.Passes.Fan.LowerWestRoute



end

-- source: Tile.Construction.Passes.Fan.MiddleWestFullRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

theorem westMoveNat_eq (p : Parity) (k : Nat) (hk : k < 30) :
    westMoveNat p k = westMove p ⟨k,hk⟩ := by
  simp [westMoveNat,hk]

theorem west_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat) (hk : k < 30)
    (hbound : k+n = 30) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (westOccupied ⟨k,hk⟩)
      ((List.range' k n).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk29 : k = 29 := by omega
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied 29) ⟨westMoveNat p 29,out,middleMove p⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (westMoveNat p 29).1 (westOccupied 29)) [middleMove p]
      exact ⟨⟨xm,by simpa [westMoveNat_eq p 29 (by omega)] using
        westLast_localStep S hstock hpos p⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (westOccupied ⟨k,hk⟩)
        ⟨westMoveNat p k,out,westMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < 30 := by omega
        refine ⟨xm,?_⟩
        simpa only [westMoveNat_eq p k hk,westMoveNat_eq p (k+1) hk1]
          using west_localStep_source S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < 30 := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := westOccupied_succ ⟨k,hk⟩ hk1
        rw [westMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (westPosition ⟨k,hk⟩) (westOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem west_full_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) middleAllOccupied
      ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  have h := west_suffix_route S hstock hpos p 30 0 (by omega) (by omega) (by omega)
  simpa [westOccupied,middleAllOccupied] using h

theorem middle_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (lowerPoints false 31).length)
    (hbound : k+n = (lowerPoints false 31).length) (hn : 0 < n) :
    RouteOK S (canonicalIndex S.tileSet) (middleOccupied ⟨k,hk⟩)
      ((List.range' k n).map (middleLowerMoveNat p) ++
        (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hkLast : k = middleLast.val := by
        have hl := middleLast.isLt
        dsimp [middleLast] at hl ⊢
        omega
      have hindex : (⟨k,hk⟩ : Fin (lowerPoints false 31).length) =
          middleLast := Fin.ext hkLast
      subst k
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨middleLast.val,hk⟩)
        ⟨middleLowerMoveNat p middleLast.val,out,westMoveNat p 0⟩) ∧
        RouteOK S (canonicalIndex S.tileSet)
          (insert (middleLowerMoveNat p middleLast.val).1
            (middleOccupied ⟨middleLast.val,hk⟩))
          ((List.range' 0 30).map (westMoveNat p) ++ [middleMove p])
      constructor
      · refine ⟨xm,?_⟩
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,
          westMoveNat_eq p 0 (by omega)] using
          middleLast_localStep S hstock hpos p
      · have hroute := west_full_route S hstock hpos p
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition middleLast)
            (middleOccupied middleLast)) _ at hroute
        simpa [hindex,middleLowerMoveNat_eq p middleLast.val hk,middleLowerMove,
          westMoveNat_eq p 0 (by omega)] using hroute
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (middleOccupied ⟨k,hk⟩)
        ⟨middleLowerMoveNat p k,out,middleLowerMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        refine ⟨middleDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [middleLowerMoveNat_eq p k hk,middleLowerMoveNat_eq p (k+1) hk1,
          middleNext] using middle_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (lowerPoints false 31).length := by omega
        have h := ih (k+1) hk1 (by omega) (by omega)
        have hocc := middleOccupied_succ ⟨k,hk⟩ hk1
        rw [middleLowerMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (middlePosition ⟨k,hk⟩) (middleOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        exact h

theorem middleWestRoute_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      (middleOccupied ⟨0,by decide +kernel⟩) (middleWestRoute p) := by
  -- The polyline length is a closed fact checked once by the kernel; the suffix lemma is
  -- applied at the literal length, so elaboration never evaluates the polyline.
  have hL : (lowerPoints false 31).length = 137 := by decide +kernel
  have h := middle_suffix_route S hstock hpos p 137 0 (by rw [hL]; decide) (by rw [hL]) (by decide)
  have hr : middleWestRoute p = (List.range' 0 137).map (middleLowerMoveNat p) ++
      (List.range' 0 30).map (westMoveNat p) ++ [middleMove p] := by
    simp only [middleWestRoute, hL]
  rw [hr]
  exact h

end Tile.Construction.Passes.Fan.MiddleWestFullRoute



end

-- source: Tile.Construction.Passes.Fan.LowerWestConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestForkJoint

open Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.Construction.Passes.Fan.ReleaseLowerHandoff

theorem lowerWestPrefix_exit (p : Parity) :
    lowerWestPrefix p ++ [middleMove p] = lowerWestRoute p := by
  simp only [lowerWestPrefix,lowerWestRoute,List.append_assoc]

theorem lowerWestPrefix_first (p : Parity) :
    ∃ rest, lowerWestPrefix p = lowerSecond p :: rest := by
  have hlen : 0 < (lowerPoints true 31).length - 1 := by decide +kernel
  let rest := ((List.range' 2 ((lowerPoints true 31).length-2)).map
    (lowerMoveNat p)) ++ (List.range' 0 30).map (westMoveNat p)
  refine ⟨rest,?_⟩
  have hlen' : ((lowerPoints true 31).length-1) =
      ((lowerPoints true 31).length-2)+1 := by omega
  simp only [lowerWestPrefix,rest]
  rw [hlen',List.range'_succ,List.map_cons]
  have hfirst : lowerMoveNat p 1 = lowerSecond p := by
    cases p <;> decide +kernel
  rw [hfirst]
  congr 1

end Tile.Construction.Passes.Fan.LowerWestConsumer



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline (lowerPosition)

open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat lowerMove)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)

theorem middle_lower_piece_shift (p : Parity) (x : Int) :
    lowerPiece p false x =
      (lowerPiece p false 31).map (translateMove (pos (x-31) 0 0)) := by
  -- The lower-path flag is generalized: at the literal `false` the unifier evaluates the closed
  -- polyline `lowerPoints false 31` (beyond the default recursion depth).
  generalize false = first
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece,lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints first 31).length := by
      simpa [lowerPiece,serialPiece,lowerPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := lowerPoints_shiftX first 31 (x-31)
    rw [hx] at hpoints
    have hpoint : point (lowerPoints first x) ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩ =
        shiftX (x-31) (point (lowerPoints first 31) ⟨i,hbase⟩) := by
      simp [point,hpoints]
    simp only [lowerPiece,serialPiece,List.getElem_map,List.getElem_finRange]
    simp only [translateMove,Prod.mk.injEq]
    constructor
    · simp [hpoint,shiftX,Position.translate,pos]
      omega
    · exact lowerTile_eq p first x ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩

theorem middle_lower_piece_eq_route (p : Parity) :
    lowerPiece p false 31 =
      (List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints false 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,middleLowerMoveNat,hlen,
      middleLowerMove,roleTile,middlePosition,point]

theorem first_lower_piece_eq_route (p : Parity) :
    lowerPiece p true 31 =
      (List.range' 0 (lowerPoints true 31).length).map (lowerMoveNat p) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece]
  · intro i hi hj
    have hlen : i < (lowerPoints true 31).length := by
      simpa [lowerPiece,serialPiece] using hi
    simp [lowerPiece,serialPiece,lowerMoveNat,hlen,
      lowerMove,roleTile,lowerPosition,point]

theorem middle_west_piece_eq_route (p : Parity) :
    westRoutePiece p 31 =
      (List.range' 0 30).map (westMoveNat p) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    have hlen : i < 30 := by simpa [westRoutePiece] using hi
    simp [westRoutePiece,westMoveNat,hlen,westMove]

theorem middle_west_piece_shift (p : Parity) (x : Int) :
    westRoutePiece p x =
      (westRoutePiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    simp [westRoutePiece,translateMove,Position.translate,pos]
    omega

theorem middle_segment_shift (p : Parity) (j : Nat) :
    segmentPiece p false j =
      (segmentPiece p false 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hx : x = routeColumn j := rfl
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [← hx]
  rw [middle_lower_piece_shift p x,middle_west_piece_shift p x]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

theorem middle_segment_one_eq_route (p : Parity) :
    segmentPiece p false 1 = middleWestRoute p := by
  simp only [segmentPiece,routeColumn]
  change lowerPiece p false 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = middleWestRoute p
  rw [middle_lower_piece_eq_route,middle_west_piece_eq_route]
  rfl

theorem first_segment_one_eq_tail (p : Parity) :
    segmentPiece p true 1 = lowerMoveNat p 0 :: lowerWestRoute p := by
  have hlen : 0 < (lowerPoints true 31).length := by decide +kernel
  have hlen' : (lowerPoints true 31).length =
      (lowerPoints true 31).length - 1 + 1 := by omega
  have hrange : ((List.range' 0 (lowerPoints true 31).length).map
      (lowerMoveNat p)) =
      lowerMoveNat p 0 ::
        ((List.range' 1 ((lowerPoints true 31).length-1)).map
          (lowerMoveNat p)) := by
    conv_lhs => rw [hlen']
    rw [List.range'_succ,List.map_cons]
  simp only [segmentPiece,routeColumn]
  change lowerPiece p true 31 ++ westRoutePiece p 31 ++
    [(pos (-1) 8 5,middleForkTile p)] = _
  rw [first_lower_piece_eq_route,middle_west_piece_eq_route,hrange]
  simp only [List.cons_append,List.append_assoc,lowerWestRoute]
  rfl

attribute [local irreducible] Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute

theorem middle_segment_route_ok (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (j : Nat) :
    RouteOK S (canonicalIndex S.tileSet)
      ((middleOccupied ⟨0,by decide +kernel⟩).image
        (Position.translate (pos (routeColumn j - 31) 0 0)))
      (segmentPiece p false j) := by
  rw [middle_segment_shift,middle_segment_one_eq_route]
  exact RouteOK.translate (middleWestRoute p)
    (middleOccupied ⟨0,by decide +kernel⟩)
    (middleWestRoute_ok S hstock hpos p)
    (pos (routeColumn j - 31) 0 0)

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity



end

-- source: Tile.Construction.Passes.Fan.MiddleForkLowerFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.MiddlePolyline

theorem middleFirst_receiver (p : Parity) :
    roleTile p (.lowerMiddle middleFirstIndex) zp =
      some (.route p (.lowerStart false)) := by
  cases p <;> decide +kernel

end Tile.Construction.Passes.Fan.MiddleForkLowerFibre



end

-- source: Tile.Construction.Passes.Fan.MiddleForkHeadFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkHeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseForkBranch

theorem head_later_ne_start (p : Parity)
    (j : Fin (headPoints (-1)).length) (hj : j.val ≠ 0) :
    roleTile p (.head j) zm ≠ some (.route p .upperStart) := by
  intro hface
  simp only [roleTile,headTile] at hface
  have hz : zm ≠ zp := by decide
  simp only [hz,↓reduceIte] at hface
  simp only [serialTile] at hface
  split_ifs at hface <;> simp_all

theorem routeRole_upperStart_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r zm = some (.route p .upperStart)) :
    q = p ∧ r = .head headFirstIndex := by
  cases r with
  | head j =>
    by_cases hqp : q = p
    · subst q
      by_cases hj : j.val = 0
      · have he : j = headFirstIndex := Fin.ext hj
        exact ⟨rfl,congrArg Role.head he⟩
      · exact False.elim (head_later_ne_start p j hj hface)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun k => .route q (.headEdge k)) none
        j (.route p .upperStart)
        (by simp [hqp]) (by intro k; simp)
        (by intro d g hf; cases hf) zm
      have hs : serialTile (headPoints (-1)) (-1,8,5)
          (.route q .upperStart) (fun k => .route q (.headEdge k)) none j zm =
            some (.route p .upperStart) := by
        simpa [roleTile,headTile,zm,zp] using hface
      exact False.elim (h hs)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .upperStart)
      (by simp) (by intro k; simp)
      (by intro d g hf; cases hf; simp) zm
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile,zm,zp,xp] at hface
  | middleFork => simp [roleTile,middleForkTile,zm,zp,xp] at hface
  | west j => simp [roleTile,westTile,zm,xp,xm] at hface
  | gate bay => simp [roleTile,gateTile,zm,zp] at hface

theorem canonical_upperStart_fibre (p : Parity) :
    canonicalFanFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
  have hr : routeRoleFamily.fibre zm (some (.route p .upperStart)) =
      {roleTile p (.head headFirstIndex)} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_upperStart_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p (.head headFirstIndex),
        headFirst_receiver p⟩
  have hs : stationFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute zm p .upperStart t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.route p .upperStart)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simpa [bfLauncherTile,zp,zm,xp] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_middle_head_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (middleForkTile p) zp ↔
      t = roleTile p (.head headFirstIndex) := by
  have hface : middleForkTile p zp = some (.route p .upperStart) := by
    cases p <;> decide
  rw [mem_incomingTiles,hface]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zm)
    (some (.route p .upperStart))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hrecv : t zm = some (.route p .upperStart) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hrecv⟩
    rw [canonical_upperStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zm (some (.route p .upperStart)) := by
      rw [canonical_upperStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hrecv⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .upperStart,hrecv,rfl,hpos _⟩

end Tile.Construction.Passes.Fan.MiddleForkHeadFibre



end

-- source: Tile.Construction.Passes.Fan.SegmentTranslation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentTranslation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddleSegmentIdentity

theorem lower_piece_shift (p : Parity) (first : Bool) (x : Int) :
    lowerPiece p first x =
      (lowerPiece p first 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece,lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints first 31).length := by
      simpa [lowerPiece,serialPiece,lowerPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := lowerPoints_shiftX first 31 (x-31)
    rw [hx] at hpoints
    have hpoint : point (lowerPoints first x) ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩ =
        shiftX (x-31) (point (lowerPoints first 31) ⟨i,hbase⟩) := by
      simp [point,hpoints]
    simp only [lowerPiece,serialPiece,List.getElem_map,List.getElem_finRange]
    simp only [translateMove,Prod.mk.injEq]
    constructor
    · simp [hpoint,shiftX,Position.translate,pos]
      omega
    · exact lowerTile_eq p first x ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩

theorem segment_piece_shift (p : Parity) (first : Bool) (j : Nat) :
    segmentPiece p first j =
      (segmentPiece p first 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [lower_piece_shift p first (routeColumn j),
    middle_west_piece_shift p (routeColumn j)]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

end Tile.Construction.Passes.Fan.SegmentTranslation



end

-- source: Tile.Construction.Passes.Fan.MiddleForkStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseForkBranch

open Tile.Construction.Passes.Fan.MiddleForkHeadFibre

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestForkJoint

open Tile.Construction.Passes.Fan.HeadRanges

open Tile.Construction.Passes.Fan.HeadSegments

theorem middle_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) middleOccupied
      ⟨middleMove p,zp,headMoveNat p 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  -- Closed position facts: checked by the kernel per parity, never by the unifier
  -- (a `change` to the literal positions made it evaluate the head polyline).
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    have hhead : (headMoveNat p 0).2 = roleTile p (.head headFirstIndex) := by
      have h0 : 0 < (headPoints (-1)).length := by decide +kernel
      rw [headMoveNat_eq p 0 h0]
      change roleTile p (.head (⟨0,h0⟩ : Fin _)) =
        roleTile p (.head headFirstIndex)
      congr 1
    simpa only [middleMove,Finset.mem_singleton,hhead] using
      mem_middle_head_receivers_iff S hstock hpos p t
  · intro d hd
    by_cases hxp : d = xp
    · subst d
      left
      change nbr (pos (-1) 8 5) xp ∈ middleOccupied
      decide +kernel
    by_cases hzm : d = zm
    · subst d
      left
      change nbr (pos (-1) 8 5) zm ∈ middleOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hxp (by decide +kernel))
      | exact False.elim (hzm (by decide +kernel))
      | (cases p <;> decide +kernel)

end Tile.Construction.Passes.Fan.MiddleForkStep



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentFirst
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentFirst

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleForkLowerFibre

open Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.Construction.Passes.Fan.MiddleForkLowerStep

theorem base_middle_first (p : Parity) :
    (middleWestRoute p).head? = some (nextMiddleFirst p) := by
  have hlen : 0 < (lowerPoints false 31).length := middleFirstIndex.isLt
  have hr : (List.range' 0 (lowerPoints false 31).length).head? = some 0 := by
    cases h : (lowerPoints false 31).length with
    | zero => omega
    | succ k => simp [List.range'_succ]
  have hne : ((List.range' 0 (lowerPoints false 31).length).map
      (middleLowerMoveNat p)) ≠ [] := by
    have hm : 0 < ((List.range' 0 (lowerPoints false 31).length).map
        (middleLowerMoveNat p)).length := by simpa using hlen
    intro he
    simp [he] at hm
  rw [middleWestRoute]
  rw [List.append_assoc]
  rw [List.head?_append_of_ne_nil _ hne,
    List.head?_map,hr]
  have hmove : middleLowerMoveNat p 0 = nextMiddleFirst p := by
    rw [middleLowerMoveNat_eq p 0 hlen]
    have hi : (⟨0,hlen⟩ : Fin (lowerPoints false 31).length) =
        middleFirstIndex := Fin.ext rfl
    rw [hi]
    change (middlePosition middleFirstIndex,
      roleTile p (.lowerMiddle middleFirstIndex)) = _
    have hp : middlePosition middleFirstIndex = pos 31 8 4 := by rfl
    simp only [nextMiddleFirst,hp]
  simpa [hmove]

end Tile.Construction.Passes.Fan.MiddleSegmentFirst



end

-- source: Tile.Construction.Passes.Fan.J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory (canonicalFanFamily)

noncomputable section

theorem refFanS_tileSet : refFanS.tileSet = canonicalFanFamily.stock := rfl

theorem refFanS_pos : ∀ g, 0 < refFanS.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

open Tile.Construction.Passes.Fan.Driver (fanDriver)

end

end Tile.Construction.Passes.Fan.J



end

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_append_of serial_append_of_seam phi rawAt RLink stationOrigin_pos)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_append_of serial_append_of_seam phi rawAt RLink stationOrigin_pos)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_append_of serial_append_of_seam phi rawAt RLink stationOrigin_pos)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

/-- **A checked local step through the canonical index is a face match.** -/
theorem localStep_link {S : System 3 Label} {occ : Finset (Position 3)}
    {row : SingletonRow 3 Label}
    (h : LocalStepOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ row) :
    FLink row.current row.next := by
  obtain ⟨hnbr, -, hrecv, -⟩ := h
  have hmem : row.next.2 ∈ indexedIncoming S
      (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) row.current.2 row.out := by
    rw [hrecv]; exact Finset.mem_singleton_self _
  unfold indexedIncoming at hmem
  cases ha : row.current.2 row.out with
  | none => rw [ha] at hmem; simp at hmem
  | some l =>
    rw [ha] at hmem
    dsimp only at hmem
    split_ifs at hmem with hs
    · rw [Tile.Checker.FiniteSingletonTrace.PortIndex.mem_lookup_iff _ S.tileSet
        (Tile.Checker.FiniteSingletonTrace.canonicalIndex_checkB S.tileSet)] at hmem
      refine ⟨row.out.opposite, ?_, l, hmem.2, ?_⟩
      · rw [← hnbr]
        simp only [nbr, Position.translate, Direction.step_opposite]
        abel
      · rw [Direction.opposite_opposite]; exact ha
    · simp at hmem

theorem routeOK_ch {S : System 3 Label} : ∀ {occ : Finset (Position 3)} {a : FMove}
    {rest : List FMove},
    RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ (a :: rest) →
      FCh a rest
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => by
    obtain ⟨⟨out, hs⟩, hr⟩ := h
    exact ⟨localStep_link hs, routeOK_ch hr⟩

theorem routeOK_link {S : System 3 Label} : ∀ {occ : Finset (Position 3)} {l : List FMove},
    RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ l →
      ∀ (i : Nat) (h : i + 1 < l.length), FLink (l[i]'(by omega)) (l[i+1]'h)
  | _, [], _, _, h => absurd h (by simp)
  | _, [_], _, _, h => absurd h (by simp)
  | _, _ :: _ :: _, hr, i, h => by
    obtain ⟨⟨out, hs⟩, hr'⟩ := hr
    cases i with
    | zero => exact localStep_link hs
    | succ i =>
      have := routeOK_link hr' i (by simp at h ⊢; omega)
      simpa using this

theorem flink_translate (v : Position 3) {a b : FMove} (h : FLink a b) :
    FLink (translateMove v a) (translateMove v b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  refine ⟨e, ?_, l, hb, ha⟩
  show Position.translate e.step (Position.translate v b.1) = Position.translate v a.1
  rw [← hpos]
  simp only [Position.translate]
  abel

theorem fch_translate (v : Position 3) : ∀ {x : FMove} {l : List FMove}, FCh x l →
    FCh (translateMove v x) (l.map (translateMove v))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨flink_translate v h.1, fch_translate v h.2⟩

theorem sLink_phiF {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {a b : FMove} (h : FLink a b) : SLink (phiF side f a) (phiF side f b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName side) a.2)
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName side) b.2) e hpos
        (Tile.Construction.Passes.Fan.String.labelName side l)
    (by simp [GlueLift.liftTile_apply, hb]) (by simp [GlueLift.liftTile_apply, ha])
  unfold phiF fanTile
  rw [← hf]
  exact hlink

theorem ch_phiF {side : Fin 4} {f : NativeFrame} (hf : f.turn =
    Tile.Construction.Passes.Fan.String.outerFrame side) :
    ∀ {x : FMove} {l : List FMove}, FCh x l → Ch (phiF side f x) (l.map (phiF side f))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨sLink_phiF hf h.1, ch_phiF hf h.2⟩

theorem serial_of_fch {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {x : FMove} {l : List FMove} (h : FCh x l) : Serial ((x :: l).map (phiF side f)) := by
  rw [List.map_cons, serial_cons_iff]
  exact ch_phiF hf h

theorem path_of_route {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {S : System 3 Label} {occ : Finset (Position 3)} {l : List FMove} {y : FMove} (v : Position 3)
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ (l ++ [y])) :
    PathTo ((l.map (translateMove v)).map (phiF side f)) (phiF side f (translateMove v y)) := by
  cases l with
  | nil => trivial
  | cons a t =>
    have hc := ch_phiF hf (fch_translate v (routeOK_ch h))
    simpa [PathTo, List.map_append] using hc

theorem translateMove_zero (m : FMove) : translateMove 0 m = m := by
  apply Prod.ext
  · show Position.translate 0 m.1 = m.1
    simp [Position.translate]
  · rfl

theorem refS_stock : refS.tileSet =
    Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock :=
  Tile.Construction.Passes.Fan.J.refFanS_tileSet

theorem refS_pos : ∀ g, 0 < refS.glue.strength g := Tile.Construction.Passes.Fan.J.refFanS_pos

section Root

variable (root : Root)

theorem fanFrame_turn : root.fanFrame.turn = Tile.Construction.Passes.Fan.String.outerFrame
    root.side := by
  rw [show root.fanFrame.turn = root.frame.turn from rfl, root.frame_eq,
    Tile.Construction.Passes.Fup.Links.cbpFrameIndex_eq_outerFrame]
  rfl

theorem fanWord_length_pos : 0 < root.fanWord.bits.length := by
  simp [Root.fanWord, Root.rawPhaseWord]

theorem fanStateAt_succ (c : ℕ) (hc : c < root.fanWord.bits.length) :
    root.fanStateAt (c + 1) =
      Tile.Construction.Passes.Fan.StructuralMachine.nextState (root.fanStateAt c)
          (root.fanWord.bits[c]'hc) := by
  unfold Root.fanStateAt
  rw [List.take_succ, List.getElem?_eq_getElem hc, Option.toList_some,
    Tile.Construction.Passes.Fan.StructuralWord.fanRun_append]
  rfl

theorem fanFinal_eq : root.fanFinalState = root.fanStateAt root.fanWord.bits.length := by
  unfold Root.fanFinalState Root.fanStateAt
  rw [List.take_length]

theorem fanStation_placed (c : Fin root.fanWord.bits.length) :
    placed (.fanStation root c) =
      ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)).map (translateMove (pos (32 * (c.val : ℤ)) 0 0))).map
        (phiF root.side root.fanFrame) := by
  rw [← stationOrigin_pos (D := Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) rfl
      c.isLt]
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_map]
  rfl

theorem fanStation_path (live : root.fanFinalState = .done) (c : Fin root.fanWord.bits.length) :
    PathTo (placed (.fanStation root c))
      (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        ((Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).exit (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)
          (decide (c.val + 1 = root.fanWord.bits.length))))) := by
  rw [fanStation_placed]
  have hlive : fanLast root c.val = true →
      (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).live (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt) = true := by
    intro hf
    have hc : c.val + 1 = root.fanWord.bits.length := by simpa [fanLast] using hf
    apply decide_eq_true
    show Tile.Construction.Passes.Fan.StructuralMachine.nextState _ _ = _
    rw [← fanStateAt_succ root c.val c.isLt, hc, ← fanFinal_eq, live]
  exact path_of_route (fanFrame_turn root) _
    (Tile.Construction.Passes.Fan.DriverRoute.fan_obligations_route refS refS_stock refS_pos
        root.fanParity
      _ _ _ hlive)

theorem fanStation_head (c : Fin root.fanWord.bits.length) :
    (placed (.fanStation root c)).head? =
      some (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
            (root.fanStateAt c.val)
          false .lu))) := by
  rw [fanStation_placed, List.head?_map, List.head?_map]
  have h : (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt)).head? =
      some (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (root.fanStateAt c.val)
        false .lu) :=
    Tile.Construction.Passes.Fan.Driver.template_head _ _ _
  rw [h]
  rfl

theorem fanStations_path (live : root.fanFinalState = .done) :
    PathTo (fanStations root)
      (phiF root.side root.fanFrame (translateMove
        (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
        (pos 31 2 0, Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity))) := by
  have hL := fanWord_length_pos root
  have h := path_flatMap hL (fun c => placed (.fanStation root c))
    (fun c => phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        ((Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).exit (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)
          (decide (c.val + 1 = root.fanWord.bits.length)))))
    (fun c => fanStation_path root live c)
    (fun c d hcd => by
      rw [fanStation_head]
      have hne : ¬ (c.val + 1 = root.fanWord.bits.length) := by
        have := d.isLt
        omega
      rw [decide_eq_false hne]
      have hst : root.fanStateAt d.val = Tile.Construction.Passes.Fan.StructuralMachine.nextState
          (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt) := by
        rw [hcd]; exact fanStateAt_succ root c.val c.isLt
      rw [hst]
      refine congrArg (fun m => some (phiF root.side root.fanFrame m)) ?_
      apply Prod.ext
      · funext a
        fin_cases a <;> simp [translateMove, Tile.Construction.Passes.Fan.Driver.fanDriver, pos,
          Position.translate_apply, hcd] <;> ring
      · rfl)
  simp only [fanStations]
  simp only at h
  have hfin : decide (root.fanWord.bits.length - 1 + 1 = root.fanWord.bits.length) = true := by
    simp only [decide_eq_true_eq]; omega
  rw [hfin] at h
  simpa [Tile.Construction.Passes.Fan.Driver.fanDriver] using h

theorem tail_piece_shift (p : Parity) (x : Int) :
    Tile.Construction.Passes.Fan.Route.tailPiece p x =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Fan.Route.tailPiece,
      Tile.Construction.Passes.Fan.Route.serialPiece,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length]
  · intro i hi hj
    have hbase : i < (Tile.Construction.Passes.Fan.Route.tailPoints 31).length := by
      simpa [Tile.Construction.Passes.Fan.Route.tailPiece,
          Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX 31 (x-31)
    rw [hx] at hpoints
    have hpoint : Tile.Construction.Passes.Fan.Route.point
        (Tile.Construction.Passes.Fan.Route.tailPoints x) ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩ =
        Tile.Construction.Passes.Fan.StructuralTranslate.shiftX (x-31)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.tailPoints
              31) ⟨i, hbase⟩) := by
      simp [Tile.Construction.Passes.Fan.Route.point, hpoints]
    simp only [Tile.Construction.Passes.Fan.Route.tailPiece,
        Tile.Construction.Passes.Fan.Route.serialPiece, List.getElem_map,
      List.getElem_finRange]
    simp only [translateMove, Prod.mk.injEq]
    constructor
    · simp [hpoint, Tile.Construction.Passes.Fan.StructuralTranslate.shiftX, Position.translate,
        pos]
      omega
    · exact Tile.Construction.Passes.Fan.StructuralTranslate.tailTile_eq p x ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩

theorem map_flatMap' {α β : Type} (g : ℕ → List α) (φ : α → β) :
    ∀ l : List ℕ, (l.flatMap g).map φ = l.flatMap fun i => (g i).map φ
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, map_flatMap' g φ l]

theorem range_succ_reverse (m : ℕ) :
    (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

/-- The FAN reset of a root, unfolded. -/
theorem fanReset_placed (live : root.fanFinalState = .done) :
    placed (.fanReset root live) =
      ((Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity
            (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ) + 31) ++
          [(pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ) + 31) 8 5,
            Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]).map
          (phiF root.side root.fanFrame)) ++
        (List.range root.fanWord.bits.length).reverse.flatMap fun i =>
          (Tile.Construction.Passes.Fan.Route.segmentPiece root.fanParity
            (decide (i + 1 = root.fanWord.bits.length)) (i + 1)).map
            (phiF root.side root.fanFrame) := by
  simp only [placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset, List.map_map, List.map_append,
        map_flatMap']
  rfl

theorem lowerMoveNat_zero (p : Parity) :
    Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0 =
      (pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  rw [Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat_eq p 0
    Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex.isLt]
  rfl

/-- The first lower cell of a segment normal form. -/
theorem segment_one_head (p : Parity) (first : Bool) :
    ∃ t, (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).head? = some (pos 31 8 4, t) ∧
      (first = false → t zp = some (.route p (.lowerStart false))) ∧
      (first = true → t = Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  cases first
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerMiddle Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirstIndex), ?_,
      fun _ => Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirst_receiver p, fun h => by
          cases h⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route,
      Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first]
    rfl
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex), ?_,
          (fun h => by cases h),
      fun _ => rfl⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail,
        List.head?_cons,
      lowerMoveNat_zero]

theorem segment_one_last (p : Parity) (first : Bool) :
    (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).getLast? =
      some (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  have h : Tile.Construction.Passes.Fan.Route.routeColumn 1 - 32 = -1 := by decide
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, h, List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- Transport a structural route along its list identity before exposing its first link. -/
theorem routeOK_ch_of_eq {S : System 3 Label} {occ : Finset (Position 3)}
    {l : List FMove} {x : FMove} {rest : List FMove}
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ l)
    (he : l=x::rest) : FCh x rest := by
  subst l
  exact routeOK_ch h

theorem fch_cons {x y : FMove} {rest : List FMove}
    (hxy : FLink x y) (hrest : FCh y rest) : FCh x (y::rest) := ⟨hxy,hrest⟩

attribute [local irreducible] FCh

/-- Every segment normal form is a serial chain. -/
theorem segment_one_fch_of (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock)
    (hpos : ∀ g,0<S.glue.strength g) (p : Parity) (first : Bool) :
    ∃ x rest, Tile.Construction.Passes.Fan.Route.segmentPiece p first
        1 = x :: rest ∧ FCh x rest := by
  cases first
  · have h := Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_route_ok S hstock
      hpos
      p 1
    have hb := Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first p
    rw [← Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route] at hb
    cases hs : Tile.Construction.Passes.Fan.Route.segmentPiece p false 1 with
    | nil => rw [hs] at hb; simp at hb
    | cons x rest =>
      exact ⟨x, rest, rfl, routeOK_ch_of_eq h hs⟩
  · have hlw := Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute_ok S hstock hpos p
    have hstep := Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerFirst_localStep S hstock
        hpos p
    obtain ⟨rest, hrest⟩ := Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_first p
    have hroute : Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p =
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p ::
          (rest ++ [Tile.Construction.Passes.Fan.WestForkJoint.middleMove p]) := by
      have hh := (Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_exit p).symm
      rw [hrest,List.cons_append] at hh
      exact hh
    refine ⟨Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0,
        Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p,
      Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail p, ?_⟩
    rw [hroute]
    apply fch_cons
    · rw [lowerMoveNat_zero]
      exact localStep_link hstep
    · exact routeOK_ch_of_eq hlw hroute

/-- The reference-system instance of the abstract structural route proof. -/
theorem segment_one_fch (p : Parity) (first : Bool) :
    ∃ x rest, Tile.Construction.Passes.Fan.Route.segmentPiece p first 1=x::rest ∧ FCh x rest :=
  segment_one_fch_of refS refS_stock refS_pos p first

/-- Middle fork `(-1,8,5)` to the next lower cell `(-1,8,4)`. -/
theorem fork_lower_link (p : Parity) (t : PhysicalTile 3 Label)
    (ht : t zp = some (.route p (.lowerStart false))) :
    FLink (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p)
        (pos (-1) 8 4, t) := by
  refine ⟨zp, ?_, _, ht, ?_⟩
  · show Position.translate zp.step (pos (-1) 8 4) = pos (-1) 8 5
    decide
  · show Tile.Construction.Passes.Fan.Route.middleForkTile p zm = _
    rfl

/-- The last middle fork to the first head cell
(`Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep`). -/
theorem fork_head_link (p : Parity) :
    FLink (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0) :=
  localStep_link (Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep refS refS_stock
      refS_pos p)

theorem segP_eq (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    segP p L j side f =
      ((Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (j = L)) 1).map
        (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j - 31) 0 0))).map
            (phiF side f) := by
  unfold segP
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift]

theorem segP_serial {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    (p : Parity) (L j : ℕ) : Serial (segP p L j side f) := by
  rw [segP_eq]
  obtain ⟨x, rest, hx, hch⟩ := segment_one_fch p (decide (j = L))
  rw [hx, List.map_cons]
  exact serial_of_fch hf (fch_translate _ hch)

theorem segP_last (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    (segP p L j side f).getLast? =
      some (phiF side f (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j - 31)
          0 0)
        (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p))) := by
  rw [segP_eq, List.getLast?_map, List.getLast?_map, segment_one_last]
  rfl

theorem segP_ne_nil (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    segP p L j side f ≠ [] := by
  intro h
  have := segP_last p L j side f
  rw [h] at this
  simp at this

theorem segsP_succ (p : Parity) (L m : ℕ) (side : Fin 4) (f : NativeFrame) :
    segsP p L (m + 1) side f = segP p L (m + 1) side f ++ segsP p L m side f := by
  unfold segsP
  rw [range_succ_reverse, List.flatMap_cons]

theorem segsP_props {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    (p : Parity) (L : ℕ) : ∀ m, 1 ≤ m → m ≤ L →
      Serial (segsP p L m side f) ∧
      (segsP p L m side f).head? = (segP p L m side f).head? ∧
      (segsP p L m side f).getLast? =
        some (phiF side f (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p))
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    have hs : segsP p L 1 side f = segP p L 1 side f := by
      rw [segsP_succ]; simp [segsP]
    rw [hs, segP_last]
    refine ⟨segP_serial hf p L 1, rfl, ?_⟩
    have hz : pos (Tile.Construction.Passes.Fan.Route.routeColumn 1 - 31) 0 0 =
        (0 : Position 3) := by
      funext a; fin_cases a <;> decide
    rw [hz, translateMove_zero]
  | m + 2, _, hm => by
    obtain ⟨hser, hhead, hlast⟩ := segsP_props hf p L (m + 1) (by omega) (by omega)
    rw [segsP_succ]
    obtain ⟨t, ht, htz, -⟩ := segment_one_head p false
    have hdec : decide (m + 1 = L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have hhead' : (segsP p L (m + 1) side f).head? =
        some (phiF side f (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn
            (m + 1) - 31) 0 0)
          (pos 31 8 4, t))) := by
      rw [hhead, segP_eq, hdec, List.head?_map, List.head?_map, ht]
      rfl
    refine ⟨serial_append_of_seam (segP_serial hf p L (m + 2)) hser ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [segP_last] at ha
      rw [hhead'] at hb
      simp only [Option.some.injEq] at ha hb
      subst ha hb
      apply sLink_phiF hf
      have hl := flink_translate (pos (Tile.Construction.Passes.Fan.Route.routeColumn (m + 2) - 31)
          0 0)
        (fork_lower_link p t (htz rfl))
      convert hl using 1
      apply Prod.ext
      · funext a
        fin_cases a <;> simp [translateMove, Tile.Construction.Passes.Fan.Route.routeColumn, pos,
          Position.translate_apply] <;> ring
      · rfl
    · obtain ⟨y, hy⟩ : ∃ y, (segP p L (m + 2) side f).head? = some y := by
        cases h : segP p L (m + 2) side f with
        | nil => exact absurd h (segP_ne_nil _ _ _ _ _)
        | cons y _ => exact ⟨y, rfl⟩
      rw [hy]; exact head?_append_of hy
    · rw [List.getLast?_append, hlast]
      rfl

theorem reset_tail_eq (p : Parity) (L : ℕ) :
    Tile.Construction.Passes.Fan.Route.tailPiece p (32 * ((L - 1 : ℕ) : ℤ) + 31) ++
        [(pos (32 * ((L - 1 : ℕ) : ℤ) + 31) 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile
            p)] =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31 ++
          [(pos 31 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile p)]).map
        (translateMove (pos (32 * ((L - 1 : ℕ) : ℤ)) 0 0)) := by
  rw [tail_piece_shift p (32 * ((L - 1 : ℕ) : ℤ) + 31), List.map_append]
  have h : 32 * ((L - 1 : ℕ) : ℤ) + 31 - 31 = 32 * ((L - 1 : ℕ) : ℤ) := by ring
  rw [h]
  congr 1
  simp only [List.map_cons, List.map_nil, translateMove, List.cons.injEq, Prod.mk.injEq, and_true]
  funext a; fin_cases a <;> simp [pos, Position.translate_apply] <;> ring

theorem fanHead_placed (live : root.fanFinalState = .done) :
    placed (.fanHead root live) =
      ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
        (Tile.Construction.Passes.Fan.HeadSegments.headMove root.fanParity)).map
        (phiF root.side root.fanFrame) := by
  simp only [placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.map_map]
  rfl

theorem headMoveNat_get (p : Parity) (k : ℕ) (hk : k <
    (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length)
    (h : k < ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p)).length) :
    ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p))[k]'h =
      Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k := by
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p k hk, List.getElem_map,
      List.getElem_finRange]
  rfl

theorem serial_map_of {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {l : List FMove} (h : ∀ (i : ℕ) (hi : i + 1 < l.length), FLink (l[i]'(by omega)) (l[i+1]'hi)) :
    Serial (l.map (phiF side f)) := by
  intro i hi
  simp only [List.getElem_map]
  exact sLink_phiF hf (h i (by simpa using hi))

theorem range_link {S : System 3 Label} {occ : Finset (Position 3)} (p : Parity) (lo n : ℕ)
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ
      ((List.range' lo n).map (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p)))
    (k : ℕ) (hlo : lo ≤ k) (hk : k + 1 < lo + n) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p (k + 1)) := by
  have := routeOK_link h (k - lo) (by simp; omega)
  simp only [List.getElem_map, List.getElem_range'] at this
  convert this using 2 <;> omega

theorem headMove_fst (p : Parity) (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints
    (-1)).length) :
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p i).1 =
      pos (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
          (-1)) i).1
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i).2.1
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i).2.2 := rfl

/-- A continuing head fork links to the next head cell (bays `0` and `1`). -/
theorem continuing_link (p : Parity) (k : Fin 2) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        (Tile.Construction.Passes.Fan.HeadBays.continuingBay k)))
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        (Tile.Construction.Passes.Fan.HeadBays.continuingBay k) + 1)) := by
  obtain ⟨hzm, hzp⟩ := Tile.Construction.Passes.Fan.HeadBays.continuing_faces p k
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
          (Tile.Construction.Passes.Fan.HeadBays.continuingBay k) + 1)
      (Tile.Construction.Passes.Fan.HeadBays.continuing_next_lt k),
    Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p _
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt _)]
  refine ⟨zp, ?_, _, hzp, hzm⟩
  have h1 := (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
      (Tile.Construction.Passes.Fan.HeadBays.continuingBay k)).1
  have h2 := Tile.Construction.Passes.Fan.HeadBays.continuing_source_point k
  change Position.translate zp.step
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p
          (Tile.Construction.Passes.Fan.HeadBays.bayNextIndex k)).1 =
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p
      (Tile.Construction.Passes.Fan.HeadBays.bayForkIndex
          (Tile.Construction.Passes.Fan.HeadBays.continuingBay k))).1
  rw [headMove_fst, headMove_fst, h1, h2]
  fin_cases k <;> decide

/-- **Consecutive head cells link** up to the terminal fork (index `135`). -/
theorem head_link (p : Parity) (k : ℕ) (hk : k + 1 < 136) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p (k + 1)) := by
  rcases Nat.lt_or_ge k 49 with h49 | h49
  · exact range_link p 0 50 (Tile.Construction.Passes.Fan.HeadRanges.headA_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le h49 with rfl | h49
  · exact continuing_link p 0
  rcases Nat.lt_or_ge k 92 with h92 | h92
  · exact range_link p 50 43 (Tile.Construction.Passes.Fan.HeadRanges.headB_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le h92 with rfl | h92
  · exact continuing_link p 1
  · exact range_link p 93 43 (Tile.Construction.Passes.Fan.HeadRanges.headC_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)

theorem bayForkNat_le (bay : Bay) : Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay ≤ 135 := by
  fin_cases bay <;> decide

/-- The head through the fork of `bay` is serial. -/
theorem headTake_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        bay + 1)) := by
  rw [fanHead_placed, ← List.map_take]
  apply serial_map_of (fanFrame_turn root)
  intro i hi
  have hb := bayForkNat_le bay
  have hlt := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay
  simp only [List.length_take, List.length_map, List.length_finRange] at hi
  rw [List.getElem_take, List.getElem_take,
    headMoveNat_get root.fanParity i (by omega), headMoveNat_get root.fanParity (i + 1) (by omega)]
  exact head_link root.fanParity i (by omega)

theorem headTake_head (live : root.fanFinalState = .done) (bay : Bay) :
    ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
        1)).head? =
      some (phiF root.side root.fanFrame (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat
          root.fanParity 0)) := by
  have h0 : 0 < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
    have := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay; omega
  rw [List.head?_take, if_neg (Nat.add_one_ne_zero _), fanHead_placed, List.head?_map,
    List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h0),
    headMoveNat_get root.fanParity 0 h0]
  rfl

/-- The fork of bay `k` links to its gate. -/
theorem gate_link (p : Parity) (k : Bay) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat k))
      (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ k),
          Tile.Construction.Passes.Fan.Core.gateTile p k) := by
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p _
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt k)]
  refine ⟨zm, ?_, .gateWire p k, Tile.Construction.Passes.Fan.HeadBays.bay_gate_receiver p k,
    Tile.Construction.Passes.Fan.HeadBays.bay_gate_face p k⟩
  have h1 := (Tile.Construction.Passes.Fan.HeadBays.bay_source_point k).1
  change Position.translate zm.step (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ k)) =
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkIndex k)).1
  rw [headMove_fst, h1]
  fin_cases k <;> decide

theorem take_getLast (live : root.fanFinalState = .done) (bay : Bay) :
    ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
        1)).getLast? =
      some (phiF root.side root.fanFrame
        (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay))) := by
  have hlt := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay
  rw [fanHead_placed, ← List.map_take, List.getLast?_map, List.take_succ,
    List.getElem?_eq_getElem (by simpa using hlt), Option.toList_some, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, Option.map_some,
    headMoveNat_get root.fanParity _ hlt]

/-- **Item E**: the FAN trunk through any gate is one serial chain. -/
theorem fan_serial_proof (live : root.fanFinalState = .done) (bay : Bay) :
    Serial (fanTrunk root live bay) := by
  have hf := fanFrame_turn root
  have hL := fanWord_length_pos root
  obtain ⟨hsegS, hsegH, hsegL⟩ := segsP_props hf root.fanParity root.fanWord.bits.length
    root.fanWord.bits.length (by omega) le_rfl
  have hsegs : ((List.range root.fanWord.bits.length).reverse.flatMap fun i =>
      (Tile.Construction.Passes.Fan.Route.segmentPiece root.fanParity
        (decide (i + 1 = root.fanWord.bits.length)) (i + 1)).map
        (phiF root.side root.fanFrame)) =
      segsP root.fanParity root.fanWord.bits.length root.fanWord.bits.length root.side
        root.fanFrame := rfl
  have htail := Tile.Construction.Passes.Fan.ReleaseTailFork.tailPiece_fork_lower_route refS
      refS_stock refS_pos
    root.fanParity
  have htail' : RouteOK refS (Tile.Checker.FiniteSingletonTrace.canonicalIndex refS.tileSet)
      {pos 31 8 6, pos 31 1 0}
      ((Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity 31 ++
          [(pos 31 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]) ++
        [(pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile root.fanParity
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))]) := by
    simpa only [List.append_assoc, List.singleton_append] using htail
  have hpathT := path_of_route (side := root.side) hf
    (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0) htail'
  obtain ⟨t0, ht0, -, ht0e⟩ := segment_one_head root.fanParity true
  have hw : pos (Tile.Construction.Passes.Fan.Route.routeColumn root.fanWord.bits.length - 31) 0 0 =
      pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0 := by
    apply congrArg (fun z : Int => pos z 0 0)
    have hcalc : ∀ L : Nat, 0<L → Tile.Construction.Passes.Fan.Route.routeColumn L-31=
        32*((L-1 : Nat) : Int) := by
      intro L hL
      simp only [Tile.Construction.Passes.Fan.Route.routeColumn]
      omega
    exact hcalc _ hL
  have hsegHead : (segsP root.fanParity root.fanWord.bits.length root.fanWord.bits.length
      root.side root.fanFrame).head? =
      some (phiF root.side root.fanFrame
        (translateMove (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
          (pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile root.fanParity
            (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)))) := by
    rw [hsegH, segP_eq, decide_eq_true (rfl : root.fanWord.bits.length = root.fanWord.bits.length),
        List.head?_map,
      List.head?_map, ht0, ht0e rfl, hw]
    rfl
  have hReset : Serial (placed (.fanReset root live)) := by
    rw [fanReset_placed, hsegs, reset_tail_eq]
    exact serial_of_path hpathT hsegS hsegHead
  have hResetHead : (placed (.fanReset root live)).head? =
      some (phiF root.side root.fanFrame (translateMove
        (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
        (pos 31 2 0, Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity))) := by
    rw [fanReset_placed, reset_tail_eq]
    refine head?_append_of ?_
    rw [List.head?_map, List.head?_map]
    have hh : (Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity 31 ++
        [(pos 31 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]).head?=
        some (pos 31 2 0,Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity) :=
      by
        obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp
          (Tile.Construction.Passes.Fan.ReleaseHandoff.resetHead_tailFirst root.fanParity)
        rw [htail]
        rfl
    rw [hh]
    rfl
  have hResetLast : (placed (.fanReset root live)).getLast? =
      some (phiF root.side root.fanFrame
        (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile root.fanParity)) := by
    rw [fanReset_placed, hsegs, List.getLast?_append, hsegL]
    rfl
  have hSR : Serial (fanStations root ++ placed (.fanReset root live)) :=
    serial_of_path (fanStations_path root live) hReset hResetHead
  have hHT : Serial ((placed (.fanHead root live)).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) :=
    headTake_serial root live bay
  have hHTHead : ((placed (.fanHead root live)).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)).head? =
      some (phiF root.side root.fanFrame (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat
          root.fanParity 0)) := by
    exact headTake_head root live bay
  have hSRH : Serial (fanStations root ++ placed (.fanReset root live) ++
      (placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
          1)) := by
    refine serial_append_of_seam hSR hHT ?_
    intro a b ha hb
    rw [List.getLast?_append, hResetLast] at ha
    rw [hHTHead] at hb
    simp only [Option.some_or, Option.some.injEq] at ha hb
    subst ha hb
    exact sLink_phiF hf (fork_head_link root.fanParity)
  refine serial_append_of_seam hSRH (Tile.Construction.Intake.DeliveryLinks.serial_singleton _) ?_
  intro a b ha hb
  rw [List.getLast?_append, take_getLast root live bay] at ha
  simp only [Option.some_or, Option.some.injEq] at ha
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_cons, List.map_nil,
    List.head?_cons, Option.some.injEq] at hb
  subst ha hb
  exact sLink_phiF hf (gate_link root.fanParity bay)

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms localStep_link




end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.Links in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
open Tile.Construction.Passes.Fan.Spelling in
open Tile.Construction.Labels.StringReplaceCertificate in
open _root_.String in
open String.Slice in
open String.Slice.Pattern in
open String.Slice.Pattern.Model in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming) in
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile) in
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink) in
theorem solution :
    ∀ (root : Root) (live : root.fanFinalState = .done) (bay : Bay),
    Serial (fanTrunk root live bay) :=
  @Tile.Construction.Passes.Fan.Links.fan_serial_proof
end
