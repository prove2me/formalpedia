-- Prove2me | solution 1 for Tile.Construction.Chain.Render.chain_parent_chain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:12:05.469707+00:00
-- url     : https://prove2.me/submissions/9cd52304-d0fb-469f-bea8-b5a4c33935b5

import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Theorems.hex_37.hex_86.Thm_Tile_Construction_Chain_Chain_chain_routeOK
import Definitions.hex_fd.hex_dc.Def_Tile_Gadgets_Competition_CounterRoute
import Mathlib.Tactic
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Init.Core
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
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
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Init.Data.Bool
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Cast
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Logic.Function.Basic
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Fin.Lemmas
import Init.Data.Int.DivMod.Basic
import Init.Data.Ord.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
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
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.ToString
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

end Tile.Geometry.Segments



end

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

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

theorem blankRow_code (q : Direction 3) : blankRow.code q = 0 := by
  unfold TileRow.code blankRow
  split_ifs <;> rfl

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Buckets beyond the tree are empty. -/
theorem bucketAt_of_ge (d : Direction 3) (hwf : (s.bucket d).wfB = true) (c : Nat)
    (hc : (s.bucket d).size ≤ c) : s.bucketAt d c = [] := by
  unfold bucketAt
  rw [T.get?_eq _ hwf, List.getElem?_eq_none]
  · rfl
  · rw [← T.size_eq_length _ hwf]; exact hc

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

theorem decodePort_eq_some (c : Nat) (l : Fin N) (h : decodePort N c = some l) :
    c = l.val + 1 := by
  cases c with
  | zero => simp [decodePort] at h
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, Option.some.injEq] at h
        subst h
        rfl
      · simp [decodePort, hk] at h

theorem mem_portFiber_iff (h : s.OK (N := N)) (key : PortKey 3 (Fin N))
    (tile : PhysicalTile 3 (Fin N)) :
    tile ∈ s.portFiber key ↔ tile ∈ s.tileSet ∧ tile key.1 = key.2 := by
  rcases key with ⟨d, port⟩
  cases port with
  | none => simp [portFiber]
  | some l =>
      simp only [portFiber, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hlt, hcode⟩ := h.sound d l.val i hi
        refine ⟨(mem_tileSet_iff _).2 ⟨i, hlt, rfl⟩, ?_⟩
        show decodePort N ((s.rowAt i).code d) = some l
        rw [hcode]
        simp [decodePort, l.isLt]
      · rintro ⟨hmem, hport⟩
        obtain ⟨i, hlt, rfl⟩ := (mem_tileSet_iff _).1 hmem
        refine ⟨i, h.complete d i hlt l.val (decodePort_eq_some _ l hport), rfl⟩

/-- **The tree buckets are the port graph of the stock.** -/
theorem portIndex_check (h : s.OK (N := N)) :
    (s.portIndex (N := N)).checkB (s.tileSet (N := N)) = true := by
  unfold PortIndex.checkB
  apply decide_eq_true_iff.mpr
  ext ⟨⟨direction, port⟩, tile⟩
  rw [PortIndex.mem_expectedPortEntries_iff]
  simp only [PortIndex.proposedEntries, portIndex, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨key, t, ht, hk, rfl⟩
    subst hk
    exact (mem_portFiber_iff h _ t).1 ht
  · intro hmem
    exact ⟨(direction, port), tile, (mem_portFiber_iff h (direction, port) tile).2 hmem, rfl, rfl⟩

variable (s)

variable {s}

/-- **A receiver query is a tree lookup.** -/
theorem indexedIncoming_tileAt (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (i : Nat) (out : Direction 3) :
    indexedIncoming S s.portIndex (s.tileAt i) out =
      ((s.receiversIdx (s.rowAt i) out).map (s.tileAt (N := N))).toFinset := by
  have htile : s.tileAt i out = decodePort N ((s.rowAt i).code out) := rfl
  unfold indexedIncoming receiversIdx
  rw [htile]
  generalize (s.rowAt i).code out = c
  cases c with
  | zero => simp [decodePort]
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, hphysics, physics, zero_lt_one, if_true,
          PortIndex.lookup, portIndex, Finset.mem_univ, portFiber]
      · -- an out-of-range code decodes to a blank face, and its bucket is empty
        have hnil : s.bucketAt out.opposite k = [] :=
          s.bucketAt_of_ge _ (h.bucket_wf _) k (le_trans (h.bucket_size _) (Nat.le_of_not_lt hk))
        simp [decodePort, hk, hnil]

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Gadgets.CertifiedRouteFromRouteOK
section

set_option autoImplicit false

namespace Tile.Gadgets.CertifiedRouteFromRouteOK

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Gadgets.Competition

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A checked receiver edge has a positive bond in the reverse direction used
by `Competition.PositiveBond`: the second placement is the candidate and the
first is its already installed neighbour. -/
theorem localStep_positiveBond (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (current next : PhysicalMove (d := d) (Label := Label))
    (out : Direction d)
    (hlocal : LocalStepOK S index occupied ⟨current, out, next⟩) :
    PositiveBond S (Move.toPlacement S current) (Move.toPlacement S next) := by
  rcases hlocal with ⟨hposition, _, hfibre, _⟩
  have hmem : next.2 ∈ indexedIncoming S index current.2 out := by
    rw [hfibre]
    simp
  rw [indexedIncoming_eq_incomingTiles S index hindex] at hmem
  have hbond := (mem_incomingTiles.mp hmem).2
  refine ⟨out.opposite, ?_, ?_⟩
  · change nbr next.1 out.opposite = current.1
    rw [← hposition]
    exact nbr_nbr_opposite current.1 out
  · first
    | (simpa [bondStrength, Move.toPlacement] using hbond)
    | (unfold bondStrength; exact hbond)

/-- Every consecutive pair in a checked route is positively bonded.  The
last singleton row of `RouteOK` imposes no outgoing edge. -/
theorem routeOK_positiveChain (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (hroute : RouteOK S index occupied route) :
    List.IsChain (PositiveBond S) (route.map (Move.toPlacement S)) := by
  induction route generalizing occupied with
  | nil => simp
  | cons current rest ih =>
      cases rest with
      | nil => simp
      | cons next tail =>
          obtain ⟨⟨out, hlocal⟩, htail⟩ := hroute
          simp only [List.map_cons]
          apply List.isChain_cons_cons.mpr
          exact ⟨localStep_positiveBond S index hindex occupied current next out hlocal,
            ih (insert current.1 occupied) htail⟩

end Tile.Gadgets.CertifiedRouteFromRouteOK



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

-- source: Tile.Checker.GenStock
section

set_option autoImplicit false

namespace Tile.Checker.IndexTree

variable {α : Type}

theorem T.ofFnAux_size (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).size = n
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, _ => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · simp only [T.ofFnAux, h0, if_false, T.size]

theorem T.ofFnAux_wf (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).wfB = true
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, h => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.wfB, Bool.and_eq_true, beq_iff_eq,
          T.ofFnAux_size f fuel _ _ h1, T.ofFnAux_size f fuel _ _ h2,
          T.ofFnAux_wf f fuel _ _ h1, T.ofFnAux_wf f fuel _ _ h2, and_true]
        omega

/-- **Lookup in a generated tree is the rule.** -/
theorem T.ofFnAux_get? (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → ∀ i,
      (T.ofFnAux f fuel lo n).get? i = if i < n then some (f (lo + i)) else none
  | 0, lo, n, h, i => by
      have : n = 0 := by omega
      subst this; simp [T.ofFnAux, T.get?]
  | fuel + 1, lo, n, h, i => by
      by_cases h0 : n = 0
      · subst h0; simp [T.ofFnAux, T.get?]
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.get?, T.ofFnAux_size f fuel _ _ h1]
        by_cases hl : i < n / 2
        · rw [if_pos hl, T.ofFnAux_get? f fuel lo _ h1 i, if_pos hl, if_pos (by omega)]
        · rw [if_neg hl]
          by_cases he : i = n / 2
          · rw [if_pos he, if_pos (by omega), he]
          · rw [if_neg he, T.ofFnAux_get? f fuel _ _ h2]
            by_cases hr : i - n / 2 - 1 < n - n / 2 - 1
            · rw [if_pos hr, if_pos (by omega)]
              congr 2
              omega
            · rw [if_neg hr, if_neg (by omega)]

@[simp] theorem T.ofFn_size (f : Nat → α) (n : Nat) : (T.ofFn f n).size = n :=
  T.ofFnAux_size f n 0 n le_rfl

theorem T.ofFn_wf (f : Nat → α) (n : Nat) : (T.ofFn f n).wfB = true :=
  T.ofFnAux_wf f n 0 n le_rfl

theorem T.ofFn_get? (f : Nat → α) (n i : Nat) :
    (T.ofFn f n).get? i = if i < n then some (f i) else none := by
  rw [T.ofFn, T.ofFnAux_get? f n 0 n le_rfl, Nat.zero_add]

end Tile.Checker.IndexTree

namespace Tile.Checker.TreeStock

open Tile.Geometry Tile.Checker.IndexTree

theorem TileRow.ofCodes_code (f : Direction 3 → Nat) (q : Direction 3) :
    (TileRow.ofCodes f).code q = f q := by
  revert q
  apply Stock.dir_cases (fun q => (TileRow.ofCodes f).code q = f q) <;>
    simp [TileRow.ofCodes, TileRow.code, xm, xp, ym, yp, zm, zp]

namespace Stock

variable {N : Nat} (s : Stock)

end Stock

namespace GenStock

variable {N : Nat} (g : GenStock N)

theorem count_eq : g.toStock.count = g.nR := T.ofFn_size _ _

theorem rowAt_eq (i : Nat) (hi : i < g.nR) : g.toStock.rowAt i = g.rowOf i := by
  simp [toStock, Stock.rowAt, T.ofFn_get?, hi]

theorem bucketAt_eq (d : Direction 3) (c : Nat) :
    g.toStock.bucketAt d c = if c < N then g.bucketOf d c else [] := by
  unfold Stock.bucketAt toStock
  dsimp only
  rw [T.ofFn_get?]
  split <;> rfl

theorem codeOf_eq_succ {p : Option g.Lab} {c : Nat} (h : g.codeOf p = c + 1) :
    ∃ l, p = some l ∧ g.encL l = c := by
  cases p with
  | none => exact Nat.noConfusion h
  | some l => exact ⟨l, rfl, Nat.succ.inj h⟩

/-- **The rendered stock is consistent**, at a variable rule. -/
theorem ok : g.toStock.OK (N := N) where
  rows_wf := T.ofFn_wf _ _
  bucket_wf := fun _ => T.ofFn_wf _ _
  bucket_size := fun _ => by simp [toStock]
  sound := by
    intro d c i hi
    rw [bucketAt_eq] at hi
    split at hi
    · unfold bucketOf at hi
      split at hi
      · simp at hi
      · rename_i l hl
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        have hlt := g.encR_lt r
        refine ⟨by rw [count_eq]; exact hlt, ?_⟩
        rw [rowAt_eq g _ hlt]
        unfold rowOf
        rw [g.decR_encR r]
        dsimp only
        rw [TileRow.ofCodes_code, (g.owners_spec l d r).mp hr]
        show g.encL l + 1 = c + 1
        rw [g.encL_of_decL c l hl]
    · simp at hi
  complete := by
    intro d i hi c hc
    rw [count_eq] at hi
    rw [rowAt_eq g i hi] at hc
    unfold rowOf at hc
    split at hc
    · rw [blankRow_code] at hc; exact Nat.noConfusion hc
    · rename_i r hr
      rw [TileRow.ofCodes_code] at hc
      obtain ⟨l, hl, rfl⟩ := g.codeOf_eq_succ hc
      rw [bucketAt_eq, if_pos (g.encL_lt l)]
      unfold bucketOf
      rw [g.decL_encL l]
      dsimp only
      exact List.mem_map.mpr ⟨r, (g.owners_spec l d r).mpr hl, g.encR_of_decR i r hr⟩

end GenStock

namespace TemplateStock

variable {N : Nat} (t : TemplateStock N)

attribute [instance] TemplateStock.decLab

end TemplateStock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Chain.ProbeTailRouteCore
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailRouteCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {L : Type} [DecidableEq L]

/-- A face without a label receives nothing. -/
theorem indexed_eq_empty (S : System 3 L) (idx : PortIndex 3 L) (u : PhysicalTile 3 L)
    (e : Direction 3) (hu : u e = none) : indexedIncoming S idx u e = ∅ := by
  simp [indexedIncoming, hu]

end Tile.Construction.Chain.ProbeTailRouteCore



end

-- source: Tile.Construction.Family.DecimalNames
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem decodeDecimal_encode (n : Nat) :
    decodeDecimal (Nat.toDigits 10 n) = n := by
  simp only [decodeDecimal, Nat.ofDigitChars_ten_toDigits]

/-- The decimal text representation is injective at every natural number. -/
theorem decimal_repr_injective (a b : Nat)
    (h : toString a = toString b) : a = b := by
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa only [Nat.toList_repr, Nat.toString_eq_repr] using
      congrArg String.toList h
  calc
    a = decodeDecimal (Nat.toDigits 10 a) :=
      (decodeDecimal_encode a).symm
    _ = decodeDecimal (Nat.toDigits 10 b) := congrArg decodeDecimal hd
    _ = b := decodeDecimal_encode b

end Tile.Construction.Family.DecimalNames



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

end Tile.Construction.Prefix.PathGeometry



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

-- source: Tile.Construction.Prefix.ProbeTailSealGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.Stitch (ResetPhase)

/-- **Every spelling is its tag prefix followed by its rest.** -/
theorem spellW_eq (w : W) : spellW w = preT (tag w) ++ restW w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.WorkingReset.edge p k =
          ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
        Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.WorkingReset.edge
          Tile.Construction.Prefix.WorkingReset.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show Tile.Construction.Prefix.Return.lab "entrance" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show Tile.Construction.Prefix.Return.lab "middle" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show Tile.Construction.Prefix.Return.lab "terminal" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-- **The closed prefixes of distinct tags are incomparable** (closed check over tag pairs). -/
theorem pre_incomparable : ∀ t t' : Tag, t ≠ t' → Incomparable (preT t).toList
    (preT t').toList := by
  decide +kernel

/-- Comparable prefixes of one list. -/
theorem prefix_cases {a b : List Char} (r r' : List Char) (h : a ++ r = b ++ r') :
    a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix (List.prefix_append a r) (h ▸ List.prefix_append b r')

/-- Equal spellings have equal tags. -/
theorem tag_eq_of_spell {w w' : W} (h : spellW w = spellW w') : tag w = tag w' := by
  by_contra hne
  rw [spellW_eq, spellW_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := pre_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- Decimal numerals followed by one suffix. -/
theorem num_inj {k k' : ℕ} (s : String) (h : toString k ++ s = toString k' ++ s) : k = k' :=
  Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ ((String.append_left_inj s).mp h)

theorem ofTag_tag (w : W) : ofTag (tag w) (num w) = w := by
  cases w <;> rfl

theorem restW_eq (w : W) : restW w = restT (tag w) (num w) := by
  cases w <;> simp only [restW, restT, tag, num, String.append_assoc]

theorem num_eq_of_rest (t : Tag) (k k' : ℕ) (h : restT t k = restT t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restT] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

theorem num_ofTag (w : W) : num (ofTag (tag w) (num w)) = num w := by
  rw [ofTag_tag]

/-- **The spelling of wires is injective.** -/
theorem spellW_injective : Function.Injective spellW := by
  intro w w' h
  have ht := tag_eq_of_spell h
  rw [spellW_eq, spellW_eq, ht, String.append_right_inj, restW_eq, restW_eq, ht] at h
  have hn := num_eq_of_rest _ _ _ h
  rw [← ht, num_ofTag] at hn
  rw [ht, num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

/-- No tag prefix is a prefix of the LN spelling (closed check over the tags). -/
theorem pre_not_ln : ∀ t : Tag, ¬ (preT t).toList <+: lnS.toList := by
  decide +kernel

/-- **The LN label of the launch LU is no wire.** -/
theorem spellW_ne_ln (w : W) : spellW w ≠ lnS := by
  intro h
  rw [spellW_eq] at h
  apply pre_not_ln (tag w)
  rw [← h, String.toList_append]
  exact List.prefix_append _ _

end Tile.Construction.Prefix.ProbeTailRouteChainWire



end

-- source: Tile.Construction.Prefix.ProbeTailWorkingResetGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

theorem west_points_segment :
    points .west = axisSegment (-1,8,5) (-31,8,5) := by
  simp [points, axisSegment]
  intro k hk
  omega

/-- The augmented waypoint expansion is the actual source path. -/
theorem source_segments (p : ResetPhase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p with
  | west =>
    rw [west_points_segment]
    simp only [corners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.append_nil, List.append_assoc]
    rfl
  | _ =>
    simp only [corners, points, Tile.Construction.Prefix.Stitch.tailCorners,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners,
          Tile.Construction.Prefix.Stitch.lowerMiddleCorners,
      Tile.Construction.Prefix.Stitch.headCorners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Endpoint joins are checked only at the source waypoints. -/
theorem segments_good (p : ResetPhase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

theorem extended_chain (p : ResetPhase) :
    Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.SealLN (Phase points producer)

open Tile.Construction.Prefix.ProbeTailSealGeometry

theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem points_length_pos (p : Phase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Three final source corners each lead one step upward to the appended neighbour. -/
theorem final_toward (p : Phase) :
    toward ((points p)[(points p).length-1]'(by have := points_length_pos p; omega))
      (exitPoint p) = zp := by
  cases p <;> rfl

/-- Every original seal serial tile has distinct input and output directions.
The statement includes all cap indices, hence in particular the retained suffix;
its endpoint convention is exactly the source serialTile's final `zp` face. -/
theorem input_ne_output (p : Phase) (i : Fin (points p).length) :
    toward ((points p)[i.val])
        (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)) ≠
      (if h : i.val+1 < (points p).length then
        toward ((points p)[i.val]) ((points p)[i.val+1]'h) else zp) := by
  have hc := chain_no_backtrack (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [dif_pos hi]
    rwa [next_get _ _ _ i hi] at hc
  · rw [dif_neg hi]
    rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = zp := by
      simpa only [hj] using final_toward p
    rwa [hout] at hc

end Tile.Construction.Prefix.ProbeTailSealGeometryDirections



end

-- source: Tile.Construction.Prefix.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stock

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Prefix.StockTail

section Q6

open Tile.Construction.Prefix.StockStation Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.Transition

end Q6

section Probe

open Tile.Construction.Prefix.StockProbe

end Probe

/-- `Stock.OK`, proved at a variable rule (`GenStock.ok`). -/
theorem stock_ok : stock.OK (N := N) := gen.ok

end Tile.Construction.Prefix.Stock



end

-- source: Tile.Construction.Prefix.ReaderCheckBase
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

/-- The stock is the rule-generated stock. -/
theorem stock_eq_gen : stock = Tile.Construction.Prefix.Stock.stock := rfl

/-- **The stock certificate, by rule** (`GenStock.ok` at a variable rule; no table is evaluated). -/
theorem stock_ok_gen : stock.OK (N := labelCount) := stock_eq_gen ▸ Tile.Construction.Prefix.Stock.stock_ok

theorem stock_rows_wf : stock.rows.wfB = true := stock_ok_gen.rows_wf

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Yp : (stock.bucket yp).wfB = true := stock_ok_gen.bucket_wf yp

theorem stock_bucket_size_Yp : (stock.bucket yp).size ≤ labelCount := stock_ok_gen.bucket_size yp

theorem stock_sound_Yp :
    ∀ c i, i ∈ stock.bucketAt yp c → i < stock.count ∧ (stock.rowAt i).code yp = c + 1 :=
  stock_ok_gen.sound yp

theorem stock_complete_Yp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code yp = c + 1 → i ∈ stock.bucketAt yp c :=
  stock_ok_gen.complete yp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Ym : (stock.bucket ym).wfB = true := stock_ok_gen.bucket_wf ym

theorem stock_bucket_size_Ym : (stock.bucket ym).size ≤ labelCount := stock_ok_gen.bucket_size ym

theorem stock_sound_Ym :
    ∀ c i, i ∈ stock.bucketAt ym c → i < stock.count ∧ (stock.rowAt i).code ym = c + 1 :=
  stock_ok_gen.sound ym

theorem stock_complete_Ym :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code ym = c + 1 → i ∈ stock.bucketAt ym c :=
  stock_ok_gen.complete ym

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zp : (stock.bucket zp).wfB = true := stock_ok_gen.bucket_wf zp

theorem stock_bucket_size_Zp : (stock.bucket zp).size ≤ labelCount := stock_ok_gen.bucket_size zp

theorem stock_sound_Zp :
    ∀ c i, i ∈ stock.bucketAt zp c → i < stock.count ∧ (stock.rowAt i).code zp = c + 1 :=
  stock_ok_gen.sound zp

theorem stock_complete_Zp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zp = c + 1 → i ∈ stock.bucketAt zp c :=
  stock_ok_gen.complete zp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xp : (stock.bucket xp).wfB = true := stock_ok_gen.bucket_wf xp

theorem stock_bucket_size_Xp : (stock.bucket xp).size ≤ labelCount := stock_ok_gen.bucket_size xp

theorem stock_sound_Xp :
    ∀ c i, i ∈ stock.bucketAt xp c → i < stock.count ∧ (stock.rowAt i).code xp = c + 1 :=
  stock_ok_gen.sound xp

theorem stock_complete_Xp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xp = c + 1 → i ∈ stock.bucketAt xp c :=
  stock_ok_gen.complete xp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xm : (stock.bucket xm).wfB = true := stock_ok_gen.bucket_wf xm

theorem stock_bucket_size_Xm : (stock.bucket xm).size ≤ labelCount := stock_ok_gen.bucket_size xm

theorem stock_sound_Xm :
    ∀ c i, i ∈ stock.bucketAt xm c → i < stock.count ∧ (stock.rowAt i).code xm = c + 1 :=
  stock_ok_gen.sound xm

theorem stock_complete_Xm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xm = c + 1 → i ∈ stock.bucketAt xm c :=
  stock_ok_gen.complete xm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zm : (stock.bucket zm).wfB = true := stock_ok_gen.bucket_wf zm

theorem stock_bucket_size_Zm : (stock.bucket zm).size ≤ labelCount := stock_ok_gen.bucket_size zm

theorem stock_sound_Zm :
    ∀ c i, i ∈ stock.bucketAt zm c → i < stock.count ∧ (stock.rowAt i).code zm = c + 1 :=
  stock_ok_gen.sound zm

theorem stock_complete_Zm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zm = c + 1 → i ∈ stock.bucketAt zm c :=
  stock_ok_gen.complete zm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderStockOK
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

/-- **The stock certificate**: tree sizes exact, and in each of the six
directions every bucket entry carries its label and every labelled face is in
its bucket. -/
theorem stock_ok : stock.OK (N := labelCount) where
  rows_wf := stock_rows_wf
  bucket_wf := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_wf_Xm stock_bucket_wf_Xp stock_bucket_wf_Ym stock_bucket_wf_Yp stock_bucket_wf_Zm stock_bucket_wf_Zp
  bucket_size := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_size_Xm stock_bucket_size_Xp stock_bucket_size_Ym stock_bucket_size_Yp stock_bucket_size_Zm stock_bucket_size_Zp
  sound := Tile.Checker.TreeStock.Stock.dir_cases _ stock_sound_Xm stock_sound_Xp stock_sound_Ym stock_sound_Yp stock_sound_Zm stock_sound_Zp
  complete := Tile.Checker.TreeStock.Stock.dir_cases _ stock_complete_Xm stock_complete_Xp stock_complete_Ym stock_complete_Yp stock_complete_Zm stock_complete_Zp

/-- The tree receiver index is exactly the port graph of the stock. -/
theorem portIndex_check : (stock.portIndex (N := labelCount)).checkB tileSet = true :=
  Tile.Checker.TreeStock.Stock.portIndex_check stock_ok

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

theorem headE_X : headE .X = (-1, 18, -13, pLu .even pInitial) := by decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

theorem route_append : ∀ a b : List (CKind × ℤ), route (a ++ b) = route a ++ route b
  | [], _ => rfl
  | x :: a, b => by
      show pm x ++ route (a ++ b) = (pm x ++ route a) ++ route b
      rw [route_append a b, List.append_assoc]

theorem route_full (n m : ℕ) : route (full n m) = walkMoves n m ++ [exitMove n m] := by
  have e : full n m = ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
      (mtail n ++ (qtail 2 n ++ wtail n m))) ++ [(.X, (n : ℤ) - m)] := by
    simp [full, List.append_assoc]
  rw [e, route_append]
  rfl

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) : cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Native.ProbeTailLawU
section

set_option autoImplicit false

namespace Tile.Construction.Native.ProbeTailLawU

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

theorem refP5_glue : refP5.glue = Tile.Checker.TreeStock.physics
    Tile.Construction.Prefix.Q6serGen.labelCount := rfl

theorem idx_checkRef : Tile.Construction.Chain.Chain.idx.checkB refP5.tileSet = true :=
  Tile.Construction.Prefix.Q6serGen.portIndex_check

variable {L' : Type} [DecidableEq L']

end Tile.Construction.Native.ProbeTailLawU



end

-- source: Tile.Construction.Chain.ProbeTailNonblankFaces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailNonblankFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces

open Tile.Construction.Probe.SeamStartSafe (forkRows)

theorem regular_sound {es : List IdxEntry}
    (h : regularB es = true) {u : IdxEntry} (hu : u ∈ es)
    (d : Direction 3) (hn : (stock.rowAt u.2).code d ≠ 0) :
    u.2 ∉ forkRows ∧
      ∃ r, r ∈ stock.receiversIdx (stock.rowAt u.2) d := by
  have hrow := List.all_eq_true.mp h u hu
  rw [Bool.and_eq_true] at hrow
  refine ⟨of_decide_eq_true hrow.1, ?_⟩
  have hf := List.all_eq_true.mp hrow.2 d (mem_directions d)
  have hl : liveB u.2 d = true := by
    simpa only [decide_eq_false hn, Bool.false_or] using hf
  cases hs : stock.receiversIdx (stock.rowAt u.2) d with
  | nil => simp [liveB, hs] at hl
  | cons r rs =>
      exact ⟨r, List.mem_cons_self⟩

theorem chain_regular (k : CKind) : regularB (chainEs k) = true := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.ProbeTailNonblankFaces



end

-- source: Tile.Construction.Probe.Lu
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Lu

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- Exact original numeric renderer -> ordinary source constructor.
    Only the two named initial-LU rows and their six faces are reduced.
    There is no inventory enumeration and no state-family scan. -/
theorem initial_lu_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (b : Bool) :
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Probe.Probe.luTile p Tile.Construction.Prefix.Q6serGen.pInitial) =
      sourceLu (sourceParity p) .head b := by
  cases p <;> funext d
  all_goals
    rcases d with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> rfl

end

end Tile.Construction.Probe.Lu



end

-- source: Tile.Construction.Chain.Ref
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Ref

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Prefix.Q6serGen (Label CKind chainTmpl)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry entryIdx)

open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces (chainEs)

open Tile.Construction.Native.ProbeTailLawU (refP5)

attribute [local irreducible] incomingTiles

/-- An actual whole-tile receiver, not merely a matching face code.
    The two assumptions describe a member of the certified literal table. -/
theorem receiver_of_regular
    (es : List IdxEntry)
    (hreg : Tile.Construction.Chain.ProbeTailNonblankFaces.regularB es = true)
    (u : IdxEntry) (hu : u ∈ es) (e : Direction 3)
    (hn : (Tile.Construction.Prefix.Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (Tile.Construction.Prefix.PrefixReader.tileOf u.2) e := by
  obtain ⟨_, r, hr⟩ :=
    Tile.Construction.Chain.ProbeTailNonblankFaces.regular_sound hreg hu e hn
  refine ⟨Tile.Construction.Prefix.PrefixReader.tileOf r, ?_⟩
  rw [← indexedIncoming_eq_incomingTiles refP5 Tile.Construction.Chain.Chain.idx
    Tile.Construction.Native.ProbeTailLawU.idx_checkRef
        (Tile.Construction.Prefix.PrefixReader.tileOf u.2) e]
  change Tile.Construction.Prefix.Q6serGen.stock.tileAt
      (N := Tile.Construction.Prefix.Q6serGen.labelCount) r ∈
    indexedIncoming refP5
      (Tile.Construction.Prefix.Q6serGen.stock.portIndex
          (N := Tile.Construction.Prefix.Q6serGen.labelCount))
      (Tile.Construction.Prefix.Q6serGen.stock.tileAt (N :=
          Tile.Construction.Prefix.Q6serGen.labelCount) u.2) e
  rw [Tile.Checker.TreeStock.Stock.indexedIncoming_tileAt refP5
    Tile.Construction.Native.ProbeTailLawU.refP5_glue Tile.Construction.Prefix.Q6serGen.stock_ok]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hr)

/-- Every nonblank face of every literal CHAIN template has a genuine
    receiver in the original complete reference stock. -/
theorem chain_nonblank_reference_receiver (k : CKind)
    (a : Tile.Construction.Chain.Chain.Entry) (ha : a ∈ chainTmpl k)
    (e : Direction 3)
    (hn : (Tile.Construction.Prefix.Q6serGen.stock.rowAt a.2.2.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (Tile.Construction.Prefix.PrefixReader.tileOf a.2.2.2) e := by
  have hm : entryIdx a ∈ chainEs k := by
    change entryIdx a ∈ (chainTmpl k).map entryIdx
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact receiver_of_regular _ (Tile.Construction.Chain.ProbeTailNonblankFaces.chain_regular k)
    _ hm e hn

end Tile.Construction.Chain.Ref



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem ioT_in (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) :
    ioT a wa outs a = some wa := by simp [ioT]

theorem ioOut_mem : ∀ (outs : List (Direction 3 × W)) (e : Direction 3) (w : W),
    ioOut outs e = some w → (e, w) ∈ outs
  | [], _, _, h => by simp [ioOut] at h
  | (o, v) :: rest, e, w, h => by
      unfold ioOut at h
      split_ifs at h with he
      · cases h; subst he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ioOut_mem rest e w h)

/-- A labelled face of a one-input tile is its input or one of its outputs. -/
theorem ioT_cases (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) (e : Direction 3)
    (w : W) (h : ioT a wa outs e = some w) : (e = a ∧ w = wa) ∨ (e, w) ∈ outs := by
  unfold ioT at h
  split_ifs at h with he
  · cases h; exact Or.inl ⟨he, rfl⟩
  · exact Or.inr (ioOut_mem outs e w h)

theorem spellW_retW (p : Tile.Construction.Prefix.Return.Port) : spellW (retW p) =
    Tile.Construction.Prefix.Return.spell p := by
  cases p <;> rfl

theorem spellW_sealW (p : Tile.Construction.Prefix.SealLN.Port) :
    spellW (sealW p) = Tile.Construction.Prefix.SealLN.spell p := by
  cases p <;> rfl

theorem spell_firstW (p : ResetPhase) :
    spellW (firstW p) = Tile.Construction.Prefix.WorkingReset.firstLabel p := by cases p <;> rfl

theorem spell_finalW (p : ResetPhase) :
    spellW (finalW p) = Tile.Construction.Prefix.WorkingReset.finalLabel p := by cases p <;> rfl

theorem spell_rEdge (p : ResetPhase) (k : ℕ) :
    spellW (.rEdge p k) = Tile.Construction.Prefix.WorkingReset.edge p k := rfl

/-- The reset serial tile. -/
theorem reset_faces_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.WorkingReset.resetTile p i = spellTile (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile, spellTile, TW, inF, inW, outs, ioT,
      ioOut,
    rInF, rInW, rOutF, rOutW, rPrev]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_finalW, spell_rEdge]

/-- The reset forks. -/
theorem fork_faces_eq (b : Bool) :
    Tile.Construction.Prefix.WorkingReset.resetFork b = spellTile (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.WorkingReset.resetFork, spellTile, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

/-- **Every CHAIN source tile is the spelling of its typed tile.** -/
theorem faces_eq (r : Role) : Tile.Construction.Passes.Lift.ChainStock.faces r =
    spellTile (TW r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · exact reset_faces_eq p i
  · exact fork_faces_eq b
  · funext e
    show (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← ret_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_retW p).symm
  · funext e
    show (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← seal_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_sealW p).symm

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep toward_swap)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

@[simp] theorem role_mem_chainStock (r : Role) :
    Tile.Construction.Passes.Lift.ChainStock.faces r ∈ chainStock :=
  Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩

@[simp] theorem nodeTile_mem (q : Node) : nodeTile q ∈ chainExitStock := by
  cases q with
  | role r => exact Finset.mem_insert_of_mem (role_mem_chainStock r)
  | exit => exact Finset.mem_insert_self _ _

/-- Every stock member has a semantic receiver node.  Physical duplicates do
not matter: only existence is used below. -/
theorem node_of_mem {t : TileS} (ht : t ∈ chainExitStock) :
    ∃ q : Node, nodeTile q = t := by
  rw [chainExitStock, Finset.mem_insert] at ht
  rcases ht with rfl | ht
  · exact ⟨.exit, rfl⟩
  · obtain ⟨r, -, hr⟩ := Finset.mem_image.mp ht
    exact ⟨.role r, hr⟩

@[simp] theorem xm_opposite : (xm : Direction 3).opposite = xp := rfl

@[simp] theorem xp_opposite : (xp : Direction 3).opposite = xm := rfl

@[simp] theorem ym_opposite : (ym : Direction 3).opposite = yp := rfl

@[simp] theorem yp_opposite : (yp : Direction 3).opposite = ym := rfl

@[simp] theorem zm_opposite : (zm : Direction 3).opposite = zp := rfl

@[simp] theorem zp_opposite : (zp : Direction 3).opposite = zm := rfl

theorem direction_ne_opposite (d : Direction 3) : d ≠ d.opposite := by
  intro h
  have hs := congrArg Direction.sign h
  cases hd : d.sign <;> simp [Direction.opposite, hd, AxisSign.opposite] at hs

/-- A geometric neighbour equation is one of the six coordinate unit steps.
Only the six direction constructors are split, independently of any path. -/
theorem unitStep_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp a) e =
        Tile.Construction.Prefix.ProbeTailRoutePt.cp b) : UnitStep a b := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byy, bz⟩
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [Tile.Construction.Prefix.ProbeTailRoutePt.cp, Tile.Checker.TreeStock.pos, nbr,
      Position.translate, Direction.step, AxisSign.coefficient] at hx hy hz
  all_goals simp_all [UnitStep] <;> omega

/-- Internal adjacency is inherited from the symbolic chain of the source
path with its producer and final outward neighbour. -/
theorem unit_next_of_extended_chain (xs : List Pt) (a z : Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain (a :: (xs ++ [z])))
    (i : Nat) (hi : i + 1 < xs.length) :
    UnitStep (xs[i]'(by omega)) xs[i+1] := by
  have h := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed _ hc (i+1)
    (by simp only [List.length_cons, List.length_append, List.length_singleton]; omega)
  have hg : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp
      ((a :: (xs ++ [z]))[i+1]'(by simp; omega)))
      (toward ((a :: (xs ++ [z]))[i+1]'(by simp; omega))
        ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega))) =
      Tile.Construction.Prefix.ProbeTailRoutePt.cp ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega)) :=
          h.geometry
  have hu := unitStep_of_nbr _ _ _ hg
  simpa only [List.getElem_cons_succ,
    List.getElem_append_left (show i < xs.length by omega),
    List.getElem_append_left hi] using hu

theorem reset_unit_next (p : ResetPhase) (i : ℕ)
    (h : i + 1 < (points p).length) :
    UnitStep ((points p)[i]'(by omega)) (points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _
    (Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_chain p) i h

theorem seal_unit_next (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
    (h : i + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    UnitStep ((Tile.Construction.Prefix.SealLN.points p)[i]'(by omega))
      (Tile.Construction.Prefix.SealLN.points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _ (Tile.Construction.Prefix.ProbeTailSealGeometry.extended_chain
      p) i h

/-- Consecutive reset roles have opposite output/input faces. -/
theorem rInF_succ (p : ResetPhase) (i : Fin (points p).length)
    (h : i.val + 1 < (points p).length) :
    rInF p ⟨i.val + 1, h⟩ = (rOutF p i).opposite := by
  have hu := reset_unit_next p i.val h
  simp only [rInF, rPrev, rOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- Consecutive seal roles have opposite output/input faces. -/
theorem sInF_succ (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length)
    (h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    sInF p ⟨i.val + 1, h⟩ = (sOutF p i).opposite := by
  have hu := seal_unit_next p i.val h
  simp only [sInF, sPrev, sOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- `recv` is a left inverse of every role input. -/
theorem recv_inW (r : Role) : recv (inW r) = some (.role r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · by_cases h0 : i.val = 0
    · have hi : i = ⟨0, reset_length_pos p⟩ := Fin.ext h0
      subst i
      cases p <;> rfl
    · simp only [inW, rInW, h0, if_false, recv]
      rw [dif_pos (by omega)]
      congr
      omega
  · cases b <;> rfl
  · cases r with
    | entrance i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | middle i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | terminal i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | fork => rfl
  · cases r with
    | cap i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · have h14 : 14 ≤ i.val + 13 := by omega
          have hlen : i.val + 13 + 1 <
              (Tile.Construction.Prefix.SealLN.points .cap).length := by
            have hi := i.isLt
            omega
          simp only [inW, sealInW, h0, if_false, sInW,
            Tile.Construction.Prefix.SealLN.capIndex, recv]
          simp only [show i.val + 14 ≠ 0 by omega, if_false]
          rw [dif_pos ⟨h14, hlen⟩]
          congr
    | west i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .west⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | head i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .head⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | fork => rfl

/-- Package a role once its input wire and face have been identified. -/
theorem target_role (r : Role) {o : Direction 3} {w : W}
    (hw : inW r = w) (hf : inF r = o.opposite) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  refine ⟨.role r, ?_, ?_, ?_⟩
  · rw [← hw]
    exact recv_inW r
  · exact hw
  · exact hf

theorem target_exit {o : Direction 3} {w : W}
    (hw : w = .launch) (ho : o = zp) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  subst w
  subst o
  exact ⟨.exit, rfl, rfl, rfl⟩

/-- Output of a reset serial role. -/
theorem reset_output_target (p : ResetPhase) (i : Fin (points p).length) :
    ∃ q, recv (rOutW p i) = some q ∧
      nodeInW q = rOutW p i ∧ nodeInF q = (rOutF p i).opposite := by
  by_cases h : i.val + 1 < (points p).length
  · let j : Fin (points p).length := ⟨i.val + 1, h⟩
    apply target_role (.inl (.inl ⟨p, j⟩))
    · simp [inW, rInW, rOutW, h, j]
    · simpa [inF, j] using rInF_succ p i h
  · cases p with
    | tail =>
        exact target_role (.inl (.inr true)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | lowerFirst =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerFirst i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | lowerMiddle =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerMiddle i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | west =>
        exact target_role (.inl (.inr false)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | head =>
        exact target_role (.inr (.inl (.entrance ⟨0, by decide⟩)))
          (by simp [inW, retInW, rOutW, h, finalW])
          (by simp [inF, retInF, rOutF, h,
            Tile.Construction.Prefix.WorkingReset.finalDirection])

/-- Output of a periodic-return role. -/
theorem return_output_target (r : Tile.Construction.Prefix.Return.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ retOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | entrance i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.entrance j)))
        · simp [inW, retInW, j, h34]
        · by_cases h32 : i.val = 32
          · simp [inF, retInF, j, h34, h32]
          · have hj33 : j.val ≠ 33 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h32, hj33]
  | middle i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.middle j)))
        · simp [inW, retInW, j, h34]
        · by_cases h0 : i.val = 0
          · have hj1 : j.val = 1 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h0, hj1]
          · by_cases h32 : i.val = 32
            · simp [inF, retInF, j, h34, h0, h32]
            · have hj1 : j.val ≠ 1 := by dsimp [j]; omega
              have hj33 : j.val ≠ 33 := by dsimp [j]; omega
              simp [inF, retInF, j, h34, h0, h32, hj1, hj33]
  | terminal i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst i
        exact target_role (.inr (.inr (.cap ⟨0, by decide⟩))) (by rfl) (by rfl)
      · have hn : i.val + 1 < 36 := by omega
        let j : Fin 36 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.terminal j)))
        · simp [inW, retInW, j, h35]
        · by_cases h0 : i.val = 0
          · simp [inF, retInF, j, h35, h0]
          · by_cases h1 : i.val = 1
            · simp [inF, retInF, j, h35, h0, h1]
            · by_cases h3 : i.val ≤ 3
              · have hj : j.val ≤ 4 := by dsimp [j]; omega
                have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                have hj1 : j.val ≠ 1 := by dsimp [j]; omega
                have hj2or : j.val = 2 ∨ 23 ≤ j.val ↔ j.val = 2 := by omega
                have hi34 : i.val ≠ 34 := by omega
                have hi22 : ¬ 22 ≤ i.val := by omega
                simp [inF, retInF, j, h35, h0, h1, h3, hj, hj0, hj1,
                  hj2or, hi34, hi22]
              · by_cases h21 : i.val ≤ 21
                · have hj5 : 5 ≤ j.val := by dsimp [j]; omega
                  have hj22 : j.val ≤ 22 := by dsimp [j]; omega
                  have hi34 : i.val ≠ 34 := by omega
                  have hi22 : ¬ 22 ≤ i.val := by omega
                  have hi4 : ¬ i.val < 4 := by omega
                  simp [inF, retInF, j, h35, h0, h1, h3, h21,
                    hj5, hj22, hi34, hi22, hi4]
                · by_cases h33 : i.val ≤ 33
                  · have hj23 : 23 ≤ j.val := by dsimp [j]; omega
                    have hi34 : i.val ≠ 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hj23, hi34]
                  · have hi34 : i.val = 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hi34]
  | fork =>
      simp only [retOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.middle ⟨0, by decide⟩))) (by rfl) (by rfl)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.terminal ⟨0, by decide⟩))) (by rfl) (by rfl)

/-- Output of one retained cap role. -/
theorem cap_output_target
    (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14)) :
    ∃ q, recv (sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i)) = some q ∧
      nodeInW q = sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i) ∧
      nodeInF q = (sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i)).opposite := by
  let ii := Tile.Construction.Prefix.SealLN.capIndex i
  by_cases h : ii.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length
  · have hj : i.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length - 14 := by
      dsimp [ii, Tile.Construction.Prefix.SealLN.capIndex] at h ⊢
      omega
    let j : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14) := ⟨i.val + 1, hj⟩
    apply target_role (.inr (.inr (.cap j)))
    · change sealInW (.cap j) = sOutW .cap ii
      simp only [sOutW, if_pos h]
      have hii : ii.val = i.val + 14 := rfl
      simp [sealInW, sInW, j, Tile.Construction.Prefix.SealLN.capIndex, hii] <;> omega
    · have hs := sInF_succ .cap ii h
      simpa [inF, sealInF, j, ii, Tile.Construction.Prefix.SealLN.capIndex] using hs
  · apply target_role (.inr (.inr .fork))
    · change sealInW .fork = sOutW .cap ii
      simp only [sOutW, if_neg h] <;> rfl
    · change sealInF .fork = (sOutF .cap ii).opposite
      rw [sOutF, dif_neg h]
      rfl

/-- Output of an unpatched seal serial role. -/
theorem seal_serial_output_target
    (p : Tile.Construction.Prefix.SealLN.Phase) (i : Fin
        (Tile.Construction.Prefix.SealLN.points p).length)
    (hp : p = .west ∨ p = .head) :
    ∃ q, recv (sOutW p i) = some q ∧ nodeInW q = sOutW p i ∧
      nodeInF q = (sOutF p i).opposite := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · let j : Fin (Tile.Construction.Prefix.SealLN.points p).length := ⟨i.val + 1, h⟩
    rcases hp with rfl | rfl
    · apply target_role (.inr (.inr (.west j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .west i h
    · apply target_role (.inr (.inr (.head j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .head i h
  · rcases hp with rfl | rfl
    · apply target_role (.inr (.inr .fork))
      · change sealInW .fork = sOutW .west i
        simp only [sOutW, if_neg h] <;> rfl
      · change sealInF .fork = (sOutF .west i).opposite
        rw [sOutF, dif_neg h]
        rfl
    · exact target_exit
        (by simp only [sOutW, if_neg h] <;> rfl)
        (by rw [sOutF, dif_neg h]; rfl)

/-- Output of a retained-seal role. -/
theorem seal_output_target (r : Tile.Construction.Prefix.SealLN.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ sealOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | cap i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact cap_output_target i
  | west i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .west i (Or.inl rfl)
  | head i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .head i (Or.inr rfl)
  | fork =>
      simp only [sealOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.west ⟨0, seal_length_pos .west⟩)))
          (by rfl) (by decide)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.head ⟨0, seal_length_pos .head⟩)))
          (by rfl) (by decide)

/-- Every output wire names its receiver and the receiver lies across that
output face. -/
theorem output_target {r : Role} {o : Direction 3} {w : W}
    (h : (o, w) ∈ outs r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · simp only [outs, List.mem_singleton] at h
    cases h
    exact reset_output_target p i
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact target_role
          (.inl (.inl ⟨.lowerMiddle, ⟨0, reset_length_pos .lowerMiddle⟩⟩))
          (by rfl) (by decide)
      · exact target_role
          (.inl (.inl ⟨.lowerFirst, ⟨0, reset_length_pos .lowerFirst⟩⟩))
          (by rfl) (by decide)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact target_role
        (.inl (.inl ⟨.head, ⟨0, reset_length_pos .head⟩⟩))
        (by rfl) (by decide)
  · exact return_output_target r h
  · exact seal_output_target r h

/-- Every node really carries its input wire. -/
theorem node_input (q : Node) :
    nodeTile q (nodeInF q) = some (spellW (nodeInW q)) := by
  cases q with
  | role r =>
      rw [nodeTile, nodeInF, nodeInW, faces_eq]
      change (ioT (inF r) (inW r) (outs r) (inF r)).map spellW = _
      rw [ioT_in]
      rfl
  | exit => rfl

@[simp] theorem exit_xm : exitTileT xm = none := rfl

@[simp] theorem exit_xp : exitTileT xp = some lnS := rfl

@[simp] theorem exit_ym : exitTileT ym = none := rfl

@[simp] theorem exit_yp : exitTileT yp = none := rfl

@[simp] theorem exit_zm : exitTileT zm = some launchS := rfl

@[simp] theorem exit_zp : exitTileT zp = none := rfl

/-- The exit tile can carry a CHAIN-wire spelling only on its launch input. -/
theorem exit_wire_face {f : Direction 3} {w : W}
    (h : exitTileT f = some (spellW w)) : f = zm ∧ w = .launch := by
  rcases f with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · change exitTileT xm = _ at h
    simp at h
  · change exitTileT xp = _ at h
    have hh : lnS = spellW w := by simpa only [exit_xp, Option.some.injEq] using h
    exact False.elim (spellW_ne_ln w hh.symm)
  · change exitTileT ym = _ at h
    simp at h
  · change exitTileT yp = _ at h
    simp at h
  · change exitTileT zm = _ at h
    have hh : launchS = spellW w := by simpa only [exit_zm, Option.some.injEq] using h
    refine ⟨rfl, spellW_injective ?_⟩
    simpa only [spellW] using hh.symm
  · change exitTileT zp = _ at h
    simp at h

/-- A tile in `chainExitStock` carrying `spellW w` on the intended input face
is exactly the node selected by `recv`.  This is the substantive uniqueness
fact that the choice-decoder approach left open. -/
theorem node_eq_of_receiver_face {w : W} {q q' : Node}
    (hrecv : recv w = some q)
    (hface : nodeTile q' (nodeInF q) = some (spellW w)) : q' = q := by
  cases q' with
  | role r' =>
      rw [nodeTile, faces_eq] at hface
      change (TW r' (nodeInF q)).map spellW = some (spellW w) at hface
      obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
      have hww : w' = w := spellW_injective hspell
      subst w'
      rcases ioT_cases (inF r') (inW r') (outs r') (nodeInF q) w hw' with hin | hout
      · have hr := recv_inW r'
        rw [← hin.2, hrecv] at hr
        exact (Option.some.inj hr).symm
      · obtain ⟨qr, hr, -, hdir⟩ := output_target hout
        rw [hrecv] at hr
        have heq : q = qr := Option.some.inj hr
        have hs : nodeInF q = (nodeInF q).opposite := by simpa [← heq] using hdir
        exact False.elim (direction_ne_opposite _ hs)
  | exit =>
      obtain ⟨hf, hw⟩ := exit_wire_face hface
      subst w
      have hr : recv (.launch : W) = some (.exit : Node) := rfl
      rw [hrecv] at hr
      exact (Option.some.inj hr).symm

/-- Exact singleton receiver fibre for one structural output. -/
theorem indexedIncoming_eq_node
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    {r : Role} {o : Direction 3} {w : W} {q : Node}
    (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r o = some (spellW w))
    (hrecv : recv w = some q)
    (hwire : nodeInW q = w)
    (hface : nodeInF q = o.opposite) :
    indexedIncoming S (canonicalIndex S.tileSet)
      (Tile.Construction.Passes.Lift.ChainStock.faces r) o = {nodeTile q} := by
  rw [indexedIncoming_eq_incomingTiles S _
    (canonicalIndex_checkB S.tileSet)]
  ext t
  rw [mem_incomingTiles, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hb⟩
    obtain ⟨q', hq'⟩ := node_of_mem (hstock ▸ ht)
    subst t
    obtain ⟨g, hgq, hgr, -⟩ :=
      (GluePhysics.bond_pos_iff S.glue _ _).mp hb
    rw [hprod] at hgr
    cases hgr
    have hgq' : nodeTile q' (nodeInF q) = some (spellW w) := by
      rw [hface]
      exact hgq
    exact congrArg nodeTile (node_eq_of_receiver_face hrecv hgq')
  · rintro rfl
    refine ⟨hstock ▸ nodeTile_mem q, ?_⟩
    apply (GluePhysics.bond_pos_iff S.glue _ _).mpr
    refine ⟨spellW w, ?_, hprod, hstrength _⟩
    rw [← hface, node_input, hwire]

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Chain.ProbeTailRouteChain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailRouteChain

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem forall₂_append
    {α β : Type} {R : α → β → Prop}
    {as cs : List α} {bs ds : List β}
    (h₁ : List.Forall₂ R as bs) (h₂ : List.Forall₂ R cs ds) :
    List.Forall₂ R (as ++ cs) (bs ++ ds) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h hs ih => exact List.Forall₂.cons h ih

/-- Pointwise alignment of one non-`X` piece. -/
theorem piece_alignment_aux (k : CKind) (c : ℤ) (hk : k ≠ .X) :
    ∀ (es : List Entry) (rs : List Tile.Construction.Passes.Lift.ChainStock.Role),
      es.map (fun e => liftN (Tile.Construction.Chain.Chain.dec e).2) =
        rs.map Tile.Construction.Passes.Lift.ChainStock.faces →
      (∀ e ∈ es, e ∈ chainTmpl k) →
      List.Forall₂ WalkRel
        (Tile.Construction.Chain.Chain.mv
          (Tile.Construction.Chain.Chain.atL (Tile.Construction.Chain.Chain.col c) es))
        (List.zipWith
          (fun x r =>
            { pos := Tile.Construction.Chain.Chain.cellPos
                (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col c) x)
              node := .role r })
          (es.map Tile.Construction.Chain.Chain.Entry.cell) rs)
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: es, r :: rs, h, hmem => by
      simp only [List.map_cons, List.cons.injEq] at h
      change List.Forall₂ WalkRel
        (Tile.Construction.Chain.Chain.dec
            (Tile.Construction.Chain.Chain.atE (Tile.Construction.Chain.Chain.col c) e) ::
          Tile.Construction.Chain.Chain.mv
            (Tile.Construction.Chain.Chain.atL (Tile.Construction.Chain.Chain.col c) es))
        ({ pos := Tile.Construction.Chain.Chain.cellPos
              (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col c) e.cell)
           node := .role r } ::
          List.zipWith
            (fun x r =>
              { pos := Tile.Construction.Chain.Chain.cellPos
                  (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col c) x)
                node := .role r })
            (es.map Tile.Construction.Chain.Chain.Entry.cell) rs)
      apply List.Forall₂.cons
      · exact ⟨k, c, e, r, hk, hmem e (by simp), rfl, rfl, rfl, h.1⟩
      · exact piece_alignment_aux k c hk es rs h.2
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- One complete source piece is aligned with the numeric piece. -/
theorem piece_alignment (x : CKind × ℤ) (hx : x.1 ≠ .X) :
    List.Forall₂ WalkRel (Tile.Construction.Chain.Chain.pm x) (pmA x) := by
  unfold Tile.Construction.Chain.Chain.pm pmA
  apply piece_alignment_aux x.1 x.2 hx
  · exact Tile.Construction.Passes.Lift.ChainStock.chain_source x.1 hx
  · intro e he
    exact he

theorem mtail_ne_X (n : ℕ) :
    ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) :
    ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) :
    ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

theorem chainPieces_ne_X (n m : ℕ) :
    ∀ x ∈ chainPieces n m, x.1 ≠ .X := by
  intro x hx
  simp only [chainPieces, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

/-- Alignment concatenates over a source piece list. -/
theorem route_alignment : ∀ pieces : List (CKind × ℤ),
    (∀ x ∈ pieces, x.1 ≠ .X) →
    List.Forall₂ WalkRel
      (Tile.Construction.Chain.Chain.route pieces) (routeA pieces)
  | [], _ => List.Forall₂.nil
  | x :: xs, h => by
      change List.Forall₂ WalkRel
        (Tile.Construction.Chain.Chain.pm x ++ Tile.Construction.Chain.Chain.route xs)
        (pmA x ++ routeA xs)
      exact forall₂_append
        (piece_alignment x (h x List.mem_cons_self))
        (route_alignment xs
          (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Whole exit-free walk alignment. -/
theorem walk_alignment (n m : ℕ) :
    List.Forall₂ WalkRel
      (Tile.Construction.Chain.Chain.walkMoves n m) (walkA n m) := by
  exact route_alignment (chainPieces n m) (chainPieces_ne_X n m)

/-- A walk relation contains the simpler next-node relation. -/
theorem WalkRel.nodeRel {u : NumMove} {a : Ann} (h : WalkRel u a) : NodeRel u a := by
  obtain ⟨k, c, e, r, -, -, rfl, hpos, hnode, htile⟩ := h
  refine ⟨hpos, ?_⟩
  rw [hnode]
  change liftN
      (Tile.Construction.Chain.Chain.dec
        (Tile.Construction.Chain.Chain.atE (Tile.Construction.Chain.Chain.col c) e)).2 =
    Tile.Construction.Passes.Lift.ChainStock.faces r
  rw [Tile.Construction.Chain.Chain.dec_atE]
  exact htile

/-- The first role of each source piece is the source spelling of its numeric
head.  The eight non-`X` cases use `chain_source`; the ninth is the exact LU
bridge `initial_lu_spell`. -/
theorem head_rel (k : CKind) (c : ℤ) :
    NodeRel
      (Tile.Construction.Chain.Chain.dec
        (Tile.Construction.Chain.Chain.atE (Tile.Construction.Chain.Chain.col c)
          (Tile.Construction.Chain.Chain.headE k)))
      (headA k c) := by
  constructor
  · rfl
  · rw [Tile.Construction.Chain.Chain.dec_atE]
    change liftN (Tile.Construction.Chain.Chain.dec (Tile.Construction.Chain.Chain.headE k)).2 =
      nodeTile (headNode k)
    cases k with
    | X =>
        rw [Tile.Construction.Chain.Chain.headE_X]
        simpa [headNode, nodeTile, liftN, exitTileT,
          Tile.Construction.Probe.Lu.sourceParity, Tile.Construction.Chain.Chain.dec,
          Tile.Checker.TreeStock.Stock.decode,
          Tile.Construction.Chain.Chain.ent, Tile.Construction.Probe.Probe.luTile,
              Tile.Construction.Prefix.PrefixReader.tileOf] using
          Tile.Construction.Probe.Lu.initial_lu_spell .even false
    | P =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .P (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | F =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .F (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | M =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .M (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | HE =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .HE (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | Q =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .Q (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | TC =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .TC (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | W =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .W (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h
    | HS =>
        have h := congrArg List.head?
          (Tile.Construction.Passes.Lift.ChainStock.chain_source .HS (by decide))
        simpa [headNode, nodeTile, liftN, Tile.Construction.Chain.Chain.headE, chainTmpl] using
          Option.some.inj h

/-- Numeric/source relation of the appended exit. -/
theorem exit_rel (n m : ℕ) :
    NodeRel (Tile.Construction.Chain.Chain.exitMove n m) (exitA n m) := by
  unfold Tile.Construction.Chain.Chain.exitMove exitA
  exact head_rel .X ((n : ℤ) - m)

theorem code_ne_zero_of_face
    {e : Entry} {d : Direction 3} {g : Tile.Construction.Prefix.Q6serGen.Label}
    (h : (Tile.Construction.Chain.Chain.dec e).2 d = some g) :
    (Tile.Construction.Prefix.Q6serGen.stock.rowAt e.2.2.2).code d ≠ 0 := by
  intro hz
  change Tile.Construction.Prefix.Q6serGen.stock.tileAt
      (N := Tile.Construction.Prefix.Q6serGen.labelCount)
      e.2.2.2 d = some g at h
  unfold Tile.Checker.TreeStock.Stock.tileAt
    Tile.Checker.TreeStock.TileRow.toPhysical at h
  rw [hz] at h
  simp [Tile.Checker.TreeStock.decodePort] at h

/-- This is where the numeric whole-stock certificate is used only negatively:
if its indexed fibre is empty, a CHAIN source occurrence has no label there. -/
theorem numeric_face_none_of_empty
    {u : NumMove} {a : Ann} {d : Direction 3}
    (hrel : WalkRel u a)
    (hempty : indexedIncoming Tile.Construction.Native.ProbeTailLawU.refP5
        Tile.Construction.Chain.Chain.idx u.2 d = ∅) :
    u.2 d = none := by
  cases hu : u.2 d with
  | none => rfl
  | some g =>
      obtain ⟨k, c, e, r, hk, he, huDef, -, -, -⟩ := hrel
      have hsnd :
          (Tile.Construction.Chain.Chain.dec
            (Tile.Construction.Chain.Chain.atE (Tile.Construction.Chain.Chain.col c) e)).2 =
            (Tile.Construction.Chain.Chain.dec e).2 := by
        rw [Tile.Construction.Chain.Chain.dec_atE]
        rfl
      have hbase : (Tile.Construction.Chain.Chain.dec e).2 d = some g := by
        rw [huDef, hsnd] at hu
        exact hu
      have hcode := code_ne_zero_of_face hbase
      obtain ⟨t, ht⟩ :=
        Tile.Construction.Chain.Ref.chain_nonblank_reference_receiver
          k e he d hcode
      have ht' : t ∈ incomingTiles Tile.Construction.Native.ProbeTailLawU.refP5 u.2 d := by
        rw [huDef, hsnd]
        simpa [Tile.Construction.Chain.Chain.dec, Tile.Construction.Chain.Chain.ent,
          Tile.Construction.Prefix.PrefixReader.tileOf,
          Tile.Checker.TreeStock.Stock.decode] using ht
      have hempty' : incomingTiles Tile.Construction.Native.ProbeTailLawU.refP5 u.2 d = ∅ := by
        rw [← indexedIncoming_eq_incomingTiles
          Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Chain.Chain.idx
              Tile.Construction.Native.ProbeTailLawU.idx_checkRef]
        exact hempty
      rw [hempty'] at ht'
      simp at ht'

/-- Lift one numeric local row to the exact structural receiver stock.  The
input-side neighbour is the one piece-entry blocker (initially) or the previous
route cell (recursively). -/
theorem lift_local
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    {occ : Finset (Position 3)}
    {curN nextN : NumMove} {curA nextA : Ann}
    {out : Direction 3}
    (hcur : WalkRel curN curA)
    (hnext : NodeRel nextN nextA)
    (hinput : nbr curA.pos (nodeInF curA.node) ∈ occ)
    (hN : LocalStepOK Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Chain.Chain.idx
        occ
      ⟨curN, out, nextN⟩) :
    LocalStepOK S (canonicalIndex S.tileSet) occ
      ⟨curA.move, out, nextA.move⟩ ∧
      nodeInF nextA.node = out.opposite := by
  have hcurRel := hcur
  obtain ⟨k, c, e, r, hk, he, hcurN, hcurPos, hcurNode, htile0⟩ := hcur
  obtain ⟨hnextPos, hnextTile⟩ := hnext
  obtain ⟨hadj, hfresh, hforward, hlateral⟩ := hN
  have hcurTile : liftN curN.2 = Tile.Construction.Passes.Lift.ChainStock.faces r := by
    rw [hcurN, Tile.Construction.Chain.Chain.dec_atE]
    exact htile0
  have hmemI : nextN.2 ∈ indexedIncoming Tile.Construction.Native.ProbeTailLawU.refP5
      Tile.Construction.Chain.Chain.idx curN.2 out := by
    rw [hforward]
    exact Finset.mem_singleton_self _
  have hmem : nextN.2 ∈ incomingTiles Tile.Construction.Native.ProbeTailLawU.refP5 curN.2 out := by
    rw [← indexedIncoming_eq_incomingTiles
      Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Chain.Chain.idx
          Tile.Construction.Native.ProbeTailLawU.idx_checkRef]
    exact hmemI
  obtain ⟨-, hb⟩ := mem_incomingTiles.mp hmem
  obtain ⟨g, hnextG, hcurG, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Native.ProbeTailLawU.refP5.glue _ _).mp hb
  have hcurS : Tile.Construction.Passes.Lift.ChainStock.faces r out =
      some (Tile.Construction.FrameZero.String.labelName g) := by
    rw [← hcurTile]
    change (curN.2 out).map Tile.Construction.FrameZero.String.labelName = _
    rw [hcurG]
    rfl
  rw [faces_eq] at hcurS
  change (TW r out).map spellW = some (Tile.Construction.FrameZero.String.labelName g) at hcurS
  obtain ⟨w, hwface, hspell⟩ := Option.map_eq_some_iff.mp hcurS
  have hnotInput : ¬ (out = inF r ∧ w = inW r) := by
    rintro ⟨hout, -⟩
    apply hfresh
    rw [← hadj, ← hcurPos, hout]
    simpa [hcurNode, nodeInF] using hinput
  have hout : (out, w) ∈ outs r := by
    rcases ioT_cases (inF r) (inW r) (outs r) out w hwface with h | h
    · exact False.elim (hnotInput h)
    · exact h
  obtain ⟨q, hrecv, hwire, hface⟩ := output_target hout
  have hnextS : nodeTile nextA.node out.opposite =
      some (Tile.Construction.FrameZero.String.labelName g) := by
    rw [← hnextTile]
    change (nextN.2 out.opposite).map Tile.Construction.FrameZero.String.labelName = _
    rw [hnextG]
    rfl
  have hnextW : nodeTile nextA.node (nodeInF q) = some (spellW w) := by
    rw [hface]
    simpa [hspell] using hnextS
  have hnodeNext : nextA.node = q :=
    node_eq_of_receiver_face hrecv hnextW
  have hprod : Tile.Construction.Passes.Lift.ChainStock.faces r out = some (spellW w) := by
    rw [faces_eq]
    change (TW r out).map spellW = _
    rw [hwface]
    rfl
  have hsingleton := indexedIncoming_eq_node S hstock hstrength
    hprod hrecv hwire hface
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Ann.move, hcurPos, hnextPos] using hadj
    · simpa [Ann.move, hnextPos] using hfresh
    · change indexedIncoming S (canonicalIndex S.tileSet)
        (nodeTile curA.node) out = {nodeTile nextA.node}
      rw [hcurNode, hnodeNext]
      exact hsingleton
    · intro d hd
      rcases hlateral d hd with hblocked | hempty
      · left
        simpa [Ann.move, hcurPos] using hblocked
      · right
        have hnoneN := numeric_face_none_of_empty hcurRel hempty
        have hnoneS : Tile.Construction.Passes.Lift.ChainStock.faces r d = none := by
          rw [← hcurTile]
          change (curN.2 d).map Tile.Construction.FrameZero.String.labelName = none
          rw [hnoneN]
          rfl
        change indexedIncoming S (canonicalIndex S.tileSet)
          (nodeTile curA.node) d = ∅
        rw [hcurNode]
        exact Tile.Construction.Chain.ProbeTailRouteCore.indexed_eq_empty S
            (canonicalIndex S.tileSet)
          (Tile.Construction.Passes.Lift.ChainStock.faces r) d hnoneS
  · rw [hnodeNext]
    exact hface

/-- Generic route induction.  The input blocker is propagated exactly by
`nbr_nbr_opposite` after each successful local step. -/
theorem lift_route
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (exitN : NumMove) (exitA : Ann)
    (hexit : NodeRel exitN exitA) :
    ∀ (nums : List NumMove) (anns : List Ann)
      (occ : Finset (Position 3)),
      List.Forall₂ WalkRel nums anns →
      RouteOK Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Chain.Chain.idx occ
          (nums ++ [exitN]) →
      EntryBlocked occ anns →
      RouteOK S (canonicalIndex S.tileSet) occ
        (anns.map Ann.move ++ [exitA.move])
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | curN :: restN, curA :: restA, occ, hrel, hroute, hentry => by
      cases restN with
      | nil =>
          cases restA with
          | nil =>
              obtain ⟨hcur, -⟩ := List.forall₂_cons.mp hrel
              obtain ⟨⟨out, hlocalN⟩, -⟩ := hroute
              have hinput : nbr curA.pos (nodeInF curA.node) ∈ occ := hentry
              obtain ⟨hlocalS, -⟩ :=
                lift_local S hstock hstrength hcur hexit hinput hlocalN
              exact ⟨⟨out, hlocalS⟩, trivial⟩
          | cons a as =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
      | cons nextN tailN =>
          cases restA with
          | nil =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
          | cons nextA tailA =>
              obtain ⟨hcur, htail⟩ := List.forall₂_cons.mp hrel
              obtain ⟨hnext, -⟩ := List.forall₂_cons.mp htail
              obtain ⟨⟨out, hlocalN⟩, hrouteTail⟩ := hroute
              have hinput : nbr curA.pos (nodeInF curA.node) ∈ occ := hentry
              obtain ⟨hlocalS, hnextFace⟩ :=
                lift_local S hstock hstrength hcur hnext.nodeRel hinput hlocalN
              refine ⟨⟨out, hlocalS⟩, ?_⟩
              have hpos : curA.pos = curN.1 := hcur.nodeRel.1
              rw [← hpos] at hrouteTail
              apply lift_route S hstock hstrength exitN exitA hexit
                (nextN :: tailN) (nextA :: tailA) (insert curA.pos occ)
                htail hrouteTail
              change nbr nextA.pos (nodeInF nextA.node) ∈ insert curA.pos occ
              have hforwardS : nbr curA.pos out = nextA.pos := hlocalS.1
              rw [hnextFace, ← hforwardS, nbr_nbr_opposite]
              exact Finset.mem_insert_self _ _

/-- The first P role receives from the real qfork blocker. -/
theorem walk_entry_blocked (n m : ℕ) :
    EntryBlocked (chainBlockers n m) (walkA n m) := by
  change nbr
      (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell
          (Tile.Construction.Chain.Chain.col ((n : ℤ) + 2)) (-1, 2, 0)))
      ym ∈ Tile.Construction.Chain.Chain.blockerSet n m
  have hq : Tile.Construction.Chain.Chain.cp ((n : ℤ) + 2)
      (Tile.Construction.Chain.Chain.bCell .qfork) ∈ Tile.Construction.Chain.Chain.blockerSet n m :=
    Tile.Construction.Chain.Chain.mem_blockerSet List.mem_cons_self
  change Tile.Construction.Chain.Chain.cp ((n : ℤ) + 2) (-1, 1, 0) ∈ _ at hq
  have hpos :
      nbr
        (Tile.Construction.Chain.Chain.cellPos
          (Tile.Construction.Chain.Chain.addCell
            (Tile.Construction.Chain.Chain.col ((n : ℤ) + 2)) (-1, 2, 0))) ym =
      Tile.Construction.Chain.Chain.cp ((n : ℤ) + 2) (-1, 1, 0) := by
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col,
            Tile.Checker.TreeStock.pos, nbr,
        ym, Direction.step, AxisSign.coefficient,
        Position.translate_apply, Pi.single_apply] <;> omega
  rw [hpos]
  exact hq

/-- **Intrinsic CHAIN route, including the actual PROBE LU exit.** -/
theorem chain_routeOK_source_with_exit
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (n m : ℕ) :
    RouteOK S (canonicalIndex S.tileSet) (chainBlockers n m)
      (walkMovesT n m ++ [exitT n m]) := by
  have hnum := Tile.Construction.Chain.Chain.chain_routeOK
    Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Native.ProbeTailLawU.refP5_glue n
        m
  rw [Tile.Construction.Chain.Chain.route_full] at hnum
  exact lift_route S hstock hstrength
    (Tile.Construction.Chain.Chain.exitMove n m) (exitA n m) (exit_rel n m)
    (Tile.Construction.Chain.Chain.walkMoves n m) (walkA n m)
    (chainBlockers n m) (walk_alignment n m) hnum
    (walk_entry_blocked n m)

end

end Tile.Construction.Chain.ProbeTailRouteChain



end

-- source: Tile.Construction.Chain.Render
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Render

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Gadgets.Competition Tile.Gadgets.CertifiedRouteFromRouteOK

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The frame-zero CHAIN route with its exit shares labels move by move.** -/
theorem chain_parent_chain_proof (n m : ℕ) :
    List.IsChain SParent (walkMovesT n m ++ [exitT n m]) := by
  have hr := Tile.Construction.Chain.ProbeTailRouteChain.chain_routeOK_source_with_exit sourceSystem
      rfl
    (fun _ => Nat.one_pos) n m
  have hc := routeOK_positiveChain sourceSystem (canonicalIndex sourceSystem.tileSet)
    (canonicalIndex_checkB _) _ _ hr
  have hc' := (List.isChain_map _).mp hc
  apply hc'.imp
  intro a c h
  obtain ⟨e, hp, hb⟩ := h
  obtain ⟨l, hl, hr, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  exact ⟨e, hp, l, hl, hr⟩

end

end Tile.Construction.Chain.Render



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Chain in
open Tile.Construction.Chain.Render in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann) in
theorem solution :
    ∀ (n m : ℕ),
    List.IsChain SParent (walkMovesT n m ++ [exitT n m]) :=
  @Tile.Construction.Chain.Render.chain_parent_chain_proof
end
