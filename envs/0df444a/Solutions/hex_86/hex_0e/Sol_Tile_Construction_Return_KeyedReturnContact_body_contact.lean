-- Prove2me | solution 1 for Tile.Construction.Return.KeyedReturnContact.body_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T00:01:31.127801+00:00
-- url     : https://prove2.me/submissions/5f945001-9935-469e-bdcc-c29f47972414

import Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Core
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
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
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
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
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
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
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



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

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

/-- **A good route is a checked route**: with the predecessor and the blockers
occupied, the route cells distinct and vacant of the occupied set, a good
route satisfies `RouteOK` for the canonical index (every other face of a
placed tile looks at an occupied cell or admits nothing). -/
theorem routeOK_of_good {B : Finset (Position 3)} :
    ∀ (ms : List (PhysicalMove 3 L)) (pred : Position 3) (occ : Finset (Position 3)),
      GoodRoute S B pred ms → pred ∈ occ → B ⊆ occ → (ms.map Prod.fst).Nodup →
      (∀ m ∈ ms, m.1 ∉ occ) → RouteOK S (canonicalIndex S.tileSet) occ ms
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _, _ => trivial
  | a :: b :: rest, pred, occ, ⟨⟨out, h1, h2, h3⟩, hr⟩, hpred, hB, hnd, hvac => by
    have hidx := indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
      (canonicalIndex_checkB S.tileSet)
    refine ⟨⟨out, h1, hvac b (by simp), by rw [hidx]; exact h2, fun e he => ?_⟩, ?_⟩
    · rcases h3 e he with h | h | h
      · exact Or.inl (h ▸ hpred)
      · exact Or.inl (hB h)
      · exact Or.inr (by rw [hidx]; exact h)
    · have hnd' := List.nodup_cons.mp hnd
      refine routeOK_of_good (b :: rest) a.1 (insert a.1 occ) hr (Finset.mem_insert_self _ _)
        (hB.trans (Finset.subset_insert _ _)) hnd'.2 ?_
      intro m hm hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hnd'.1 (h ▸ List.mem_map_of_mem hm)
      · exact hvac m (List.mem_cons_of_mem _ hm) h

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh (c c' : Pt) (k k' : ℕ) :
    c + sh k = c' + sh k' ↔ c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2 = c'.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

/-- Two segment cells at shifts `k > j` never meet: the bands overlap only in
the fork/west corner of `k` (`y, z = 8, 5`) and the lower-path corner of `j`
(never `8, 5`). -/
theorem seg_sep {ph ph' : Phase} {c c' : Pt} (hc : c ∈ segC ph) (hc' : c' ∈ segC ph')
    {j k : ℕ} (hjk : j < k) : c + sh k ≠ c' + sh j := by
  intro h
  rw [eq_add_sh] at h
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨b1', b2', -, b4'⟩ := (seg_geom ph').2.1 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have e1 := b3 (by omega)
  exact b4' (by omega) (h.2 ▸ e1)

/-- A segment cell at shift `k ≥ 1` never meets a head cell. -/
theorem seg_head_sep {ph : Phase} {c h : Pt} (hc : c ∈ segC ph) (hh : h ∈ headC)
    {k : ℕ} (hk : 1 ≤ k) : c + sh k ≠ h + sh 0 := by
  intro he
  rw [eq_add_sh] at he
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  exact h3 (he.2 ▸ b3 (by omega))

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

theorem segsC_nodup : ∀ k, (segsC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [segsC]
    refine (nodup_shift _ _ (seg_geom .middle).1).append (segsC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he

theorem cellsM_nodup (m : ℕ) : (cellsM m).Nodup := by
  have hT := nodup_shift _ (sh (m + 1)) tail_geom.1
  have hF := nodup_shift _ (sh (m + 1)) (seg_geom .first).1
  have hH := nodup_shift _ (sh 0) head_geom.1
  have hSH : (segsC m ++ headC.map (· + sh 0)).Nodup := by
    refine (segsC_nodup m).append hH ?_
    intro a ha hb
    obtain ⟨j, hj, -, c, hc, rfl⟩ := mem_segsC ha
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    exact seg_head_sep hc hh hj he.symm
  have hFSH : ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0))).Nodup := by
    refine hF.append hSH ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
      exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he
    · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
      exact seg_head_sep hc hh (by omega) he.symm
  refine hT.append hFSH ?_
  intro a ha hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    have := add_right_cancel he
    subst this
    exact tail_geom.2.2.2.2 c hc ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    rw [eq_add_sh] at he
    obtain ⟨-, b2, -⟩ := (seg_geom .middle).2.1 c' hc'
    have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
    push_cast at he
    omega
  · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    rw [eq_add_sh] at he
    obtain ⟨-, h2, -⟩ := head_geom.2.1 h hh
    push_cast at he
    omega

/-- A segment cell at shift `k ≥ 1` is no blocker. -/
theorem seg_not_blocker {ph : Phase} {c : Pt} (hc : c ∈ segC ph) (m k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m + 1) (hfirst : k = m + 1 → ph = .first) : c + sh k ∉ blockersL m := by
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℤ) ≤ m + 1 := by exact_mod_cast hkm
  simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
    not_exists, not_and]
  refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
  · rw [eq_add_sh] at he
    push_cast at he
    have hkm1 : k = m + 1 := by omega
    have hc0 : c = (0, 2, 0) := Prod.ext (by simp; omega) he.2
    subst hc0
    exact (seg_geom ph).2.2.2 (hfirst hkm1 ▸ hc)
  · rw [eq_add_sh] at he
    push_cast at he
    have := b3 (by omega)
    rw [this] at he
    simp at he
  · rw [eq_add_sh] at he
    push_cast at he
    have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
    by_cases hjk : (j : ℤ) + 1 = k
    · have hc0 : c = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact (seg_geom ph).2.2.1 hc
    · have := b3 (by omega)
      rw [this] at he
      simp at he

theorem cellsM_off (m : ℕ) : ∀ c ∈ cellsM m, c ∉ blockersL m := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · exact tail_geom.2.2.1 (add_right_cancel he ▸ ht)
    · rw [eq_add_sh] at he; push_cast at he; omega
    · rw [eq_add_sh] at he
      push_cast at he
      have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
      have hjm : (j : ℤ) = m := by omega
      have hc0 : t = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact tail_geom.2.2.2.1 ht
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact seg_not_blocker hc0 m (m + 1) (by omega) le_rfl (fun _ => rfl)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_segsC hc
    exact seg_not_blocker hc0 m j hj1 (by omega) (fun h => by omega)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · rw [eq_add_sh] at he; push_cast at he; omega
    · exact head_geom.2.2 (add_right_cancel he ▸ hh)
    · rw [eq_add_sh] at he; push_cast at he; omega

/-- **The keyed return is a checked route of the reference system**:
`RouteOK` for the canonical index, from the blockers occupied. -/
theorem routeOK_ref (m : ℕ) :
    RouteOK refSys (canonicalIndex refSys.tileSet) (blockers m) (routeM m) := by
  refine routeOK_of_good _ _ _ (good_route m) ?_ le_rfl ?_ ?_
  · rw [mem_blockers]; simp [blockersL]
  · rw [routeM_fst]
    exact (cellsM_nodup m).map P_injective
  · intro mv hmv hB
    have : mv.1 ∈ (routeM m).map Prod.fst := List.mem_map_of_mem hmv
    rw [routeM_fst] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
    rw [← hce, mem_blockers] at hB
    exact cellsM_off m c hc hB

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

theorem isRole_iff {t : RT} (h : isRole t = true) : ∃ r, t = .role r := by
  cases t with
  | role r => exact ⟨r, rfl⟩
  | lu => simp [isRole] at h
  | stand => simp [isRole] at h

theorem pieces_role : (tailPiece.all fun x => isRole x.2) = true ∧
    ((segPiece .first).all fun x => isRole x.2) = true ∧
    ((segPiece .middle).all fun x => isRole x.2) = true ∧
    (headPiece.all fun x => isRole x.2) = true := by
  decide

theorem role_of_piece {l : List (Pt × RT)} (h : (l.all fun x => isRole x.2) = true) (s : Pt) :
    ∀ mv ∈ l.map (toMove s), ∃ r, mv.2 = sourceFaces r := by
  intro mv hmv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmv
  obtain ⟨r, hr⟩ := isRole_iff (List.all_eq_true.mp h x hx)
  exact ⟨r, by simp [toMove, hr, tileOf]⟩

theorem segsM_role : ∀ k, ∀ mv ∈ segsM k, ∃ r, mv.2 = sourceFaces r
  | 0, mv, h => by simp [segsM] at h
  | k + 1, mv, h => by
    rw [segsM, List.mem_append] at h
    rcases h with h | h
    · exact role_of_piece pieces_role.2.2.1 _ mv h
    · exact segsM_role k mv h

theorem bodyM_role (m : ℕ) : ∀ mv ∈ bodyM m, ∃ r, mv.2 = sourceFaces r := by
  intro mv h
  simp only [bodyM, List.mem_append] at h
  rcases h with h | h | h | h
  · exact role_of_piece pieces_role.1 _ mv h
  · exact role_of_piece pieces_role.2.1 _ mv h
  · exact segsM_role m mv h
  · exact role_of_piece pieces_role.2.2.2 _ mv h

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Return.RetRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Consecutive moves of a checked route are local steps, and the step's occupied set is the
route's initial occupied set together with the cells of the earlier route moves. -/
theorem routeOK_step_occ {La : Type} [DecidableEq La] {S : System 3 La} {idx : PortIndex 3 La} :
    ∀ (l : List (Position 3 × PhysicalTile 3 La))
      (occ : Finset (Position 3)) (n : ℕ) (hn : n + 1 < l.length),
      RouteOK S idx occ l →
        ∃ occ' out, LocalStepOK S idx occ' ⟨l[n], out, l[n + 1]⟩ ∧
          ∀ p ∈ occ', p ∈ occ ∨ p ∈ (l.take n).map Prod.fst
  | [], _, n, hn, _ => absurd hn (by simp)
  | [_], _, n, hn, _ => absurd hn (by simp)
  | a :: b :: rest, occ, 0, _, h => by
    obtain ⟨out, hout⟩ := h.1
    exact ⟨occ, out, hout, fun p hp => Or.inl hp⟩
  | a :: b :: rest, occ, n + 1, hn, h => by
    obtain ⟨occ', out, hstep, hocc⟩ :=
      routeOK_step_occ (b :: rest) (insert a.1 occ) n (by simpa using hn) h.2
    refine ⟨occ', out, hstep, fun p hp => ?_⟩
    rcases hocc p hp with h1 | h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · right
        rw [h2]
        simp
      · exact Or.inl h2
    · right
      simp only [List.take_succ_cons, List.map_cons, List.mem_cons]
      exact Or.inr h1

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Return.RetRegistration



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- No body role carries `launch` on `-z` (only the LU stand-in does). -/
theorem role_zm_ne_launch : ∀ r : Role, sourceFaces r Tile.Construction.Family.SelectKeyedRoute.zm ≠
    some .launch := by
  decide +kernel

/-- No body role carries `tailEdge 0` on `+z` (only the stand-in head does). -/
theorem role_zp_ne_tail0 : ∀ r : Role, sourceFaces r Tile.Construction.Family.SelectKeyedRoute.zp ≠
    some (.tailEdge 0) := by
  decide +kernel

theorem role_ne_lu (r : Role) : sourceFaces r ≠ luTile := by
  intro h
  exact role_zm_ne_launch r (by rw [h]; rfl)

theorem role_ne_stand (r : Role) : sourceFaces r ≠ standTile := by
  intro h
  exact role_zp_ne_tail0 r (by rw [h]; rfl)

/-- A role's `launch` face is `+z`. -/
theorem launch_face (r : Role) (e : Direction 3) (h : sourceFaces r e = some .launch) :
    e = Tile.Construction.Family.SelectKeyedRoute.zp := by
  rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e .launch h with ⟨h1, -⟩ | h2
  · cases h1
  · exact h2

theorem mem_incoming (a w : PhysicalTile 3 Port) (e : Direction 3) (π : Port)
    (ha : a e = some π) (hw : w ∈ refStock) (hwe : w e.opposite = some π) :
    w ∈ incomingTiles refSys a e := by
  rw [mem_incomingTiles, ha, Tile.Construction.Passes.Out.BtermLiftJ.bond_pos_iff]
  exact ⟨hw, hwe⟩

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

theorem routeM_get (m i : ℕ) (hi : i < (bodyM m).length) :
    (routeM m)[i]'(by rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,
                        List.length_append]; omega) =
      (bodyM m)[i] := by
  simp only [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
  rw [List.getElem_append_left hi]

/-- A reference receiver of a face of a body role that a U* tile positively meets. -/
theorem ref_witness (side : Fin 4) (odd : Bool) (key : Key) (r : Role) (e : Direction 3)
    (π : Port) (hr : sourceFaces r e = some π)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxe : x (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e).opposite =
      some (Tile.Construction.Return.KeyedFibre.keyedLabel side odd key π)) :
    ∃ w ∈ incomingTiles refSys (sourceFaces r) e,
      (π ≠ .launch ∧ ∃ r', w = sourceFaces r' ∧ x = Tile.Construction.Return.KeyedFibre.keyedTile
          side odd key r') ∨
        w = luTile ∨ w = standTile := by
  by_cases hπ : π = .launch
  · subst hπ
    have he := launch_face r e hr
    subst he
    exact ⟨luTile, mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem .lu)
        rfl,
      Or.inr (Or.inl rfl)⟩
  · have hopp : (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e).opposite =
        turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e.opposite :=
      (Tile.Construction.Family.OwnedFrame.turnJ_opp _ _).symm
    rw [hopp] at hxe
    have hc := Tile.Construction.Return.KeyedFibre.star_fibre side odd key π hπ x hx _ hxe
    have hs : (Tile.Construction.Return.KeyedFibre.σ side).symm
        (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e.opposite) =
        e.opposite := Equiv.symm_apply_apply _ _
    rw [Tile.Construction.Return.KeyedFibre.Concl, hs] at hc
    rcases hc with ⟨r', hr', hxr⟩ | ⟨rfl, hz⟩
    · exact
        ⟨sourceFaces r', mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem
        (.role r')) hr',
        Or.inl ⟨hπ, r', rfl, hxr⟩⟩
    · refine
        ⟨standTile,
        mem_incoming _ _ _ _ hr (Tile.Construction.Passes.Out.BtermLiftJ.tileOf_mem .stand) ?_,
        Or.inr (Or.inr rfl)⟩
      rw [hz]
      rfl

/-- **Whole-U* contact of a placed keyed-return body cell** (any frame of the CBP turn). -/
theorem body_contact_proof (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (m i : ℕ)
        (hi : i + 1 < (bodyM m).length)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (placeMove side odd key f ((bodyM m)[i]'(by omega))).2 x d) :
    (nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d =
        (placeMove side odd key f ((bodyM m)[i + 1]'hi)).1 ∧
      x = (placeMove side odd key f ((bodyM m)[i + 1]'hi)).2) ∨
    (∃ q ∈ blockers m, nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) ∨
    (∃ q ∈ ((bodyM m).take i).map Prod.fst,
      nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) := by
  have hiR : i + 1 < (routeM m).length := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq, List.length_append]; omega
  obtain ⟨occ', out, hstep, hocc⟩ := Tile.Construction.Return.RetRegistration.routeOK_step_occ _ _ i
      hiR
    (Tile.Construction.Passes.Out.BtermLiftJ.routeOK_ref m)
  rw [routeM_get m i (by omega), routeM_get m (i + 1) hi] at hstep
  have hinc : ∀ (t : PhysicalTile 3 Port) (dir : Direction 3),
      indexedIncoming refSys (canonicalIndex refSys.tileSet) t dir = incomingTiles refSys t dir :=
    fun t dir => indexedIncoming_eq_incomingTiles _ _ (canonicalIndex_checkB _) t dir
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role m ((bodyM m)[i]'(by omega))
      (List.getElem_mem _)
  obtain ⟨rb, hrb⟩ := Tile.Construction.Passes.Out.BtermLiftJ.bodyM_role m ((bodyM m)[i + 1]'hi)
      (List.getElem_mem _)
  -- the reference face
  obtain ⟨e, rfl⟩ : ∃ e, turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e = d :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨l, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  simp only [placeMove] at hX
  rw [Tile.Construction.Family.OwnedFrame.tile_face, GlueLift.liftTile_apply] at hX
  erw [hr] at hX
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨w, hw, hwx⟩ := ref_witness side odd key r e π hπ x hx hT
  have hpl : nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1
      (turnJ (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) e) =
      f.place (nbr ((bodyM m)[i]'(by omega)).1 e) := by
    rw [← hf]
    exact place_nbr f _ e
  by_cases hout : e = out
  · subst hout
    left
    have hsingle := hstep.2.2.1
    rw [hinc, hr, hrb] at hsingle
    rw [hsingle] at hw
    have hwb := Finset.mem_singleton.mp hw
    rcases hwx with ⟨-, r', rfl, hxr⟩ | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [hpl]
        exact congrArg f.place hstep.1
      · rw [hxr]
        simp only [placeMove, hrb, ← hwb]
        rfl
    · exact absurd hwb.symm (role_ne_lu rb)
    · exact absurd hwb.symm (role_ne_stand rb)
  · right
    rcases hstep.2.2.2 e hout with hocc' | hempty
    · rcases hocc _ hocc' with hb | hpr
      · exact Or.inl ⟨_, hb, hpl⟩
      · right
        refine ⟨_, ?_, hpl⟩
        have htake : (routeM m).take i = (bodyM m).take i := by
          rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,
              List.take_append_of_le_length (by omega)]
        rw [htake] at hpr
        exact hpr
    · rw [hinc, hr] at hempty
      rw [hempty] at hw
      exact absurd hw (Finset.notMem_empty _)

end Tile.Construction.Return.KeyedReturnContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.KeyedReturnContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell) in
open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (m i : ℕ)
        (hi : i + 1 < (bodyM m).length)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (placeMove side odd key f ((bodyM m)[i]'(by omega))).2 x d),
    (nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d =
        (placeMove side odd key f ((bodyM m)[i + 1]'hi)).1 ∧
      x = (placeMove side odd key f ((bodyM m)[i + 1]'hi)).2) ∨
    (∃ q ∈ blockers m, nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) ∨
    (∃ q ∈ ((bodyM m).take i).map Prod.fst,
      nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) :=
  @Tile.Construction.Return.KeyedReturnContact.body_contact_proof
end
