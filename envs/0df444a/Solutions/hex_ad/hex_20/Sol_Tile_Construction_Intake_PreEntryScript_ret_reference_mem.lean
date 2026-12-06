-- Prove2me | solution 1 for Tile.Construction.Intake.PreEntryScript.ret_reference_mem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:47:21.77433+00:00
-- url     : https://prove2.me/submissions/0c406a6c-d6c9-4945-8b0a-ee70e432b712

import Definitions.hex_de.hex_11.Def_Tile_Construction_Return_RetNativeJ
import Theorems.hex_ea.hex_b0.Thm_Tile_Construction_Return_WinnerReturnForced_routeA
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
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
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
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Ext
import Init.SizeOf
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
import Mathlib.Algebra.Group.Hom.Basic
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
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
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
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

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

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

/-- **The computed buckets partition the rows by code** (the conclusion of
`rowBucketSortCheckB_sound`, with no certificate). -/
theorem bucketsOf_sound (count n : Nat) (codes : Array Nat) (hsize : codes.size = count)
    (hbound : ∀ i, i < count → (codes[i]?).getD 0 < n) :
    (∀ code i, i ∈ indexBucket (bucketsOf codes n) code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket (bucketsOf codes n) ((codes[i]?).getD 0)) := by
  constructor
  · intro code i hi
    obtain ⟨_, h⟩ := (mem_bucketsOf codes n code i).1 hi
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← hsize]
      exact hlt
    · simp only [h, Option.getD_some]
  · intro i hi
    refine (mem_bucketsOf codes n _ i).2 ⟨hbound i hi, ?_⟩
    have hlt : i < codes.size := by
      rw [hsize]
      exact hi
    simp only [Array.getElem?_eq_getElem hlt, Option.getD_some]

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The receiver fibre of the computed buckets is the port graph of the stock**
(`mem_rowBucketFiber_iff_of_sort` without the sort certificate). -/
theorem mem_rowBucketFiber_bucketsOf
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count n : Nat) (codes : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hsize : codes.size = count)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hbound : ∀ port, encode port < n)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode (bucketsOf codes n) port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := bucketsOf_sound count n codes hsize (fun i hi => by
    rw [hcodes i hi]
    exact hbound _)
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb := hparts.1 (encode port) i hi
    refine ⟨(hstock _).2 ⟨i, hb.1, rfl⟩, ?_⟩
    exact hencode ((hcodes i hb.1).symm.trans hb.2)
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (hstock tile).1 htile
    refine ⟨i, ?_, rfl⟩
    have hc : (codes[i]?).getD 0 = encode port := by rw [hcodes i hi, hport]
    simpa only [hc] using hparts.2 i hi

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

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

theorem expectedCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    ((expectedCodes direction)[i]?).getD 0 = faceCode (inventoryTileAt i direction) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold expectedCodes
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

theorem expectedCodes_size (direction : Direction 3) :
    (expectedCodes direction).size = stockCount := by
  simp [expectedCodes, tileRows_length]

/-- Port codes are below the bucket count. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

/-- **The computed receiver fibre is the port graph of the stock** (no certificate). -/
theorem directionEntries_of_buckets (direction : Direction 3) :
    indexedDirectionEntries direction
        (rowBucketFiber inventoryTileAt faceCode (directionRows direction)) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_bucketsOf tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount (labelCount + 1) (expectedCodes direction)
    tileSet_inventory_iff (expectedCodes_size direction)
    (fun i hi => expectedCodes_get direction i hi) faceCode_lt
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact directionEntries_of_buckets direction

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

/-- **The receiver index is exactly the port graph of the RET stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

end Tile.Construction.Return.Generated



end

-- source: Tile.Gadgets.CertifiedRouteFromRouteOK
section

set_option autoImplicit false

namespace Tile.Gadgets.CertifiedRouteFromRouteOK

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Receiver membership supplies stock membership for every successor.  The
first tile is not a receiver in `RouteOK`, so its membership is the one
independent inventory premise. -/
theorem routeOK_tiles_mem (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position d))
    (first : PhysicalMove (d := d) (Label := Label))
    (rest : List (PhysicalMove (d := d) (Label := Label)))
    (hfirstMem : first.2 ∈ S.tileSet)
    (hroute : RouteOK S index occupied (first :: rest)) :
    ∀ move ∈ first :: rest, move.2 ∈ S.tileSet := by
  induction rest generalizing occupied first with
  | nil =>
      intro move hmove
      have heq : move = first := by simpa using hmove
      subst move
      exact hfirstMem
  | cons next tail ih =>
      obtain ⟨⟨out, hlocal⟩, htail⟩ := hroute
      have hfibre := hlocal.2.2.1
      have hnextMem : next.2 ∈ S.tileSet := by
        have hmem : next.2 ∈ indexedIncoming S index first.2 out := by
          rw [hfibre]
          simp
        rw [indexedIncoming_eq_incomingTiles S index hindex] at hmem
        exact (mem_incomingTiles.mp hmem).1
      intro move hmove
      rcases List.mem_cons.mp hmove with rfl | hrest
      · exact hfirstMem
      · exact ih (insert first.1 occupied) next hnextMem htail move hrest

end Tile.Gadgets.CertifiedRouteFromRouteOK



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem decode_atE (v : Cell) (e : Entry) :
    decodeEntry (atE v e) = translateMove (cellPos v) (decodeEntry e) := by
  show (cellPos (atE v e).cell, inventoryTileAt (atE v e).row) =
    (Position.translate (cellPos v) (cellPos e.cell), inventoryTileAt e.row)
  rw [atE_cell, cellPos_addCell]
  rfl

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

theorem startT_cons : startT = startHead :: startT.tail := (rfl)

theorem walk_cons' (n m : ℕ) :
    walk n m = atE (aAnchor m n) startHead :: (atL (aAnchor m n) (startT.tail ++ ainFork) ++
      aTail m n ++ atL (bAnchor m) (astopT ++ binFork) ++ bTail m ++ bstopT) := by
  conv_lhs => rw [walk, startT_cons]
  rfl

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem claimEntry_cell : claimEntry.cell = (49, 39, 0) := templates_rule.2.2.2.2.2.2.2.2.1

theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem sepA_sound (m : ℕ) {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepA bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (aAnchor m a) p ≠ addCell (aAnchor m b) q := by
  intro heq
  simp only [addCell, aAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem sepB_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepB bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (bAnchor a) p ≠ addCell (bAnchor b) q := by
  intro heq
  simp only [addCell, bAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hx' : p.1 = q.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.2.1 - q.2.1 = 17 * (b - a) := by omega
  have hmod : (p.2.1 - q.2.1) % 17 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.2.1 - q.2.1) / 17 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hx', hz', hmod, hdiv, hbad] at hh

theorem neA {m : ℕ} {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepA bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InA m T1 O1 c) (hd : InA m T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepA_sound m h hx hy (hO a b ha hb)

theorem neB {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepB bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InB T1 O1 c) (hd : InB T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepB_sound h hx hy (hO a b ha hb)

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem nodup_famA (m : ℕ) {T : List Cell} (hT : T.Nodup)
    (hsep : sepA (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famA m T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famA, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famA m hT hsep k, ?_⟩
      intro c hc d hd
      exact neA hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inA_single hc) (inA_fam hd)

theorem nodup_famB {T : List Cell} (hT : T.Nodup)
    (hsep : sepB (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famB T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famB, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famB hT hsep k, ?_⟩
      intro c hc d hd
      exact neB hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_single hc) (inB_fam hd)

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells

theorem claimCell_eqR : claimCell = claimCellR := claimEntry_cell

theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

theorem chk_nodup :
    hCells.Nodup ∧ aPCells.Nodup ∧ astopCells.Nodup ∧ binCells.Nodup ∧ bPCells.Nodup ∧
      bstopCells.Nodup := by
  have h : hCellsR.Nodup ∧ aPCellsR.Nodup ∧ astopCellsR.Nodup ∧ binCellsR.Nodup ∧
      bPCellsR.Nodup ∧ bstopCellsR.Nodup := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The route-A pair checks (`true`: every offset; otherwise the offsets that
occur). -/
theorem chk_sepA :
    sepA (fun _ => true) [claimCell] [saNext] = true ∧
    sepA (fun _ => true) [claimCell] [caCell] = true ∧
    sepA (fun _ => true) [claimCell] hCells = true ∧
    sepA (fun _ => true) [claimCell] aPCells = true ∧
    sepA (fun _ => true) [claimCell] astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) [saNext] [saNext] = true ∧
    sepA (fun _ => true) [saNext] [caCell] = true ∧
    sepA (fun _ => true) [saNext] hCells = true ∧
    sepA (fun _ => true) [saNext] aPCells = true ∧
    sepA (fun d => decide (d ≤ 0)) [saNext] astopCells = true ∧
    sepA (fun _ => true) [caCell] hCells = true ∧
    sepA (fun d => decide (0 ≤ d)) [caCell] aPCells = true ∧
    sepA (fun _ => true) [caCell] astopCells = true ∧
    sepA (fun d => decide (d < 0)) hCells aPCells = true ∧
    sepA (fun _ => true) hCells astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) aPCells aPCells = true ∧
    sepA (fun _ => true) aPCells astopCells = true := by
  have h : sepA (fun _ => true) [claimCellR] [saNext] = true ∧
      sepA (fun _ => true) [claimCellR] [caCell] = true ∧
      sepA (fun _ => true) [claimCellR] hCellsR = true ∧
      sepA (fun _ => true) [claimCellR] aPCellsR = true ∧
      sepA (fun _ => true) [claimCellR] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) [saNext] [saNext] = true ∧
      sepA (fun _ => true) [saNext] [caCell] = true ∧
      sepA (fun _ => true) [saNext] hCellsR = true ∧
      sepA (fun _ => true) [saNext] aPCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≤ 0)) [saNext] astopCellsR = true ∧
      sepA (fun _ => true) [caCell] hCellsR = true ∧
      sepA (fun d => Decidable.decide (0 ≤ d)) [caCell] aPCellsR = true ∧
      sepA (fun _ => true) [caCell] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d < 0)) hCellsR aPCellsR = true ∧
      sepA (fun _ => true) hCellsR astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) aPCellsR aPCellsR = true ∧
      sepA (fun _ => true) aPCellsR astopCellsR = true := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, claimCell_eqR]
  exact h

/-- The route-B pair checks. -/
theorem chk_sepB :
    sepB (fun d => decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
    sepB (fun _ => true) [sbNext] [cbCell] = true ∧
    sepB (fun _ => true) [sbNext] binCells = true ∧
    sepB (fun _ => true) [sbNext] bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) [sbNext] bstopCells = true ∧
    sepB (fun _ => true) [sbNext] [cprimeIn.cell] = true ∧
    sepB (fun _ => true) [cbCell] binCells = true ∧
    sepB (fun d => decide (0 ≤ d)) [cbCell] bPCells = true ∧
    sepB (fun _ => true) [cbCell] bstopCells = true ∧
    sepB (fun _ => true) [cbCell] [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d < 0)) binCells bPCells = true ∧
    sepB (fun _ => true) binCells bstopCells = true ∧
    sepB (fun _ => true) binCells [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d ≠ 0)) bPCells bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) bPCells bstopCells = true ∧
    sepB (fun _ => true) bPCells [cprimeIn.cell] = true ∧
    sepB (fun _ => true) bstopCells [cprimeIn.cell] = true := by
  have h : sepB (fun d => Decidable.decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
      sepB (fun _ => true) [sbNext] [cbCell] = true ∧
      sepB (fun _ => true) [sbNext] binCellsR = true ∧
      sepB (fun _ => true) [sbNext] bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) [sbNext] bstopCellsR = true ∧
      sepB (fun _ => true) [sbNext] [cprimeCellR] = true ∧
      sepB (fun _ => true) [cbCell] binCellsR = true ∧
      sepB (fun d => Decidable.decide (0 ≤ d)) [cbCell] bPCellsR = true ∧
      sepB (fun _ => true) [cbCell] bstopCellsR = true ∧
      sepB (fun _ => true) [cbCell] [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d < 0)) binCellsR bPCellsR = true ∧
      sepB (fun _ => true) binCellsR bstopCellsR = true ∧
      sepB (fun _ => true) binCellsR [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d ≠ 0)) bPCellsR bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) bPCellsR bstopCellsR = true ∧
      sepB (fun _ => true) bPCellsR [cprimeCellR] = true ∧
      sepB (fun _ => true) bstopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The band checks: every route-A template cell except ASTOP has `y ≥ 8`;
route-B templates stay at `y ≤ 5` (periods: `y ≤ 21`, one pitch lower). -/
theorem chk_band :
    ([claimCell, saNext, caCell] ++ hCells ++ aPCells).all
      (fun c => decide (8 ≤ c.2.1)) = true ∧
    ([sbNext] ++ bPCells).all (fun c => decide (c.2.1 ≤ 21)) = true ∧
    ([cbCell, cprimeIn.cell] ++ binCells ++ bstopCells).all (fun c => decide (c.2.1 ≤ 5)) =
        true := by
  have h : ([claimCellR, saNext, caCell] ++ hCellsR ++ aPCellsR).all
        (fun c => Decidable.decide (8 ≤ c.2.1)) = true ∧
      ([sbNext] ++ bPCellsR).all (fun c => Decidable.decide (c.2.1 ≤ 21)) = true ∧
      ([cbCell, cprimeCellR] ++ binCellsR ++ bstopCellsR).all
        (fun c => Decidable.decide (c.2.1 ≤ 5)) = true := by
    decide +kernel
  rw [cprimeIn_cellR, hCells_eq, aPCells_eq, binCells_eq, bPCells_eq, bstopCells_eq,
    claimCell_eqR]
  exact h

/-- ASTOP (at `a_0 = b_m`) against every route-B template: only the B periods at
the lower anchors `b_g`, `g < m`, can share a column with it, and they do not. -/
theorem chk_sepAstop :
    sepB (fun _ => true) astopCells [sbNext] = true ∧
    sepB (fun _ => true) astopCells [cbCell] = true ∧
    sepB (fun _ => true) astopCells binCells = true ∧
    sepB (fun d => decide (d < 0)) astopCells bPCells = true ∧
    sepB (fun _ => true) astopCells bstopCells = true ∧
    sepB (fun _ => true) astopCells [cprimeIn.cell] = true := by
  have h : sepB (fun _ => true) astopCellsR [sbNext] = true ∧
      sepB (fun _ => true) astopCellsR [cbCell] = true ∧
      sepB (fun _ => true) astopCellsR binCellsR = true ∧
      sepB (fun d => Decidable.decide (d < 0)) astopCellsR bPCellsR = true ∧
      sepB (fun _ => true) astopCellsR bstopCellsR = true ∧
      sepB (fun _ => true) astopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem mem_blockersA {n m : ℕ} {c : Cell} (h : c ∈ blockersA n m) :
    InA m [claimCell] (· = n) c ∨ InA m [saNext] (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m [caCell] (· = 0) c := by
  simp only [blockersA, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨(n : ℤ), rfl, claimCell, List.mem_singleton_self _, h⟩
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩)

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

theorem mem_blockersB {m : ℕ} {c : Cell} (h : c ∈ blockersB m) :
    InB [sbNext] (fun a => 0 ≤ a ∧ a < m) c ∨ InB [cbCell] (· = 0) c := by
  simp only [blockersB, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (inB_fam h)
  · exact Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))

theorem bandA {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell}
    (hT : ∀ x ∈ T, 8 ≤ x.2.1) (hc : InA m T O c) : 17 * (m : ℤ) + 8 ≤ c.2.1 := by
  obtain ⟨a, -, x, hx, rfl⟩ := hc
  have := hT x hx
  simp only [addCell, aAnchor]
  omega

theorem bandB {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell} (Y : ℤ)
    (hT : ∀ x ∈ T, x.2.1 ≤ Y) (hO : ∀ a, O a → 17 * a + Y ≤ 17 * (m : ℤ) + 5)
    (hc : InB T O c) : c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  have h1 := hT x hx
  have h2 := hO a ha
  simp only [addCell, bAnchor]
  omega

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Every route-A cell (walk or blocker) other than an ASTOP cell lies at
`y ≥ 17 m + 8`. -/
theorem band_groupA {n m : ℕ} {c : Cell}
    (h : c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) :
    17 * (m : ℤ) + 8 ≤ c.2.1 := by
  have hb := band_all chk_band.1
  rcases h with h | h | h
  · rcases mem_blockersA h with h | h | h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h

/-- Every route-B cell (walk, C' entry or blocker) lies at `y ≤ 17 m + 5`. -/
theorem band_groupB {m : ℕ} {c : Cell} (h : c ∈ blockersB m ∨ c ∈ cellsWB m) :
    c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  have h21 := band_all chk_band.2.1
  have h5 := band_all chk_band.2.2
  rcases h with h | h
  · rcases mem_blockersB h with h | h
    · exact bandB 21 (fun x hx => h21 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
  · rcases mem_cellsWB h with h | h | h | h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 21 (fun x hx => h21 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx])) (fun a ha => by omega) h

/-- ASTOP, at the anchor `a_0 = b_m`, avoids every route-B cell (`chk_sepAstop`). -/
theorem astop_ne {m : ℕ} {c d : Cell} (hc : InA m astopCells (· = 0) c)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_sepAstop
  have hc' : InB astopCells (· = (m : ℤ)) c := by
    obtain ⟨a, rfl, x, hx, rfl⟩ := hc
    exact ⟨m, rfl, x, hx, by rw [bAnchor_eq_aAnchor]⟩
  rcases hd with hd | hd
  · rcases mem_blockersB hd with hd | hd
    · exact neB h1 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h2 (fun _ _ _ _ => rfl) hc' hd
  · rcases mem_cellsWB hd with hd | hd | hd | hd
    · exact neB h3 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h4 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc' hd
    · exact neB h5 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h6 (fun _ _ _ _ => rfl) hc' hd

theorem cross_ne {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m ∨ c ∈ cellsWA n m)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  have hc' : (c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨
      InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) ∨ InA m astopCells (· = 0) c := by
    rcases hc with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases mem_cellsWA hc with h | h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  rcases hc' with hc' | hc'
  · intro heq
    have h1 := band_groupA hc'
    have h2 := band_groupB hd
    rw [heq] at h1
    omega
  · exact astop_ne hc' hd

theorem sepAA {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m) (hd : d ∈ cellsWA n m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepA
  rcases mem_blockersA hc with hc | hc | hc <;> rcases mem_cellsWA hd with hd | hd | hd
  · exact neA h3 (fun _ _ _ _ => rfl) hc hd
  · exact neA h4 (fun _ _ _ _ => rfl) hc hd
  · exact neA h5 (fun _ _ _ _ => rfl) hc hd
  · exact neA h8 (fun _ _ _ _ => rfl) hc hd
  · exact neA h9 (fun _ _ _ _ => rfl) hc hd
  · exact neA h10 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h11 (fun _ _ _ _ => rfl) hc hd
  · exact neA h12 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h13 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersA (n m : ℕ) : (blockersA n m).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := chk_sepA
  rw [blockersA, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_famA m (List.nodup_singleton _) h6 n, List.nodup_singleton _, ?_⟩⟩
  · intro hmem
    rw [List.mem_append] at hmem
    have hc : InA m [claimCell] (· = n) (addCell (aAnchor m n) claimEntry.cell) :=
      ⟨n, rfl, claimCell, List.mem_singleton_self _, rfl⟩
    rcases hmem with h | h
    · exact neA h1 (fun _ _ _ _ => rfl) hc (inA_fam h) rfl
    · rw [List.mem_singleton] at h
      exact neA h2 (fun _ _ _ _ => rfl) hc ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩ rfl
  · intro c hc d hd
    rw [List.mem_singleton] at hd
    exact neA h7 (fun _ _ _ _ => rfl) (inA_fam hc) ⟨0, rfl, caCell, List.mem_singleton_self _, hd⟩

theorem nodup_cellsWA (n m : ℕ) : (cellsWA n m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, h16, h17⟩ := chk_sepA
  obtain ⟨nH, nP, nS, -⟩ := chk_nodup
  rw [cellsWA, List.nodup_append, List.nodup_append]
  refine ⟨⟨nH.map (addCell_injective _), nodup_famA m nP h16 n, ?_⟩,
    nS.map (addCell_injective _), ?_⟩
  · intro c hc d hd
    exact neA h14 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inA_single hc) (inA_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neA h15 (fun _ _ _ _ => rfl) (inA_single hc) (inA_single hd)
    · exact neA h17 (fun _ _ _ _ => rfl) (inA_fam hc) (inA_single hd)

theorem sepBB {m : ℕ} {c d : Cell} (hc : c ∈ blockersB m) (hd : d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chk_sepB
  rcases mem_blockersB hc with hc | hc <;> rcases mem_cellsWB hd with hd | hd | hd | hd
  · exact neB h3 (fun _ _ _ _ => rfl) hc hd
  · exact neB h4 (fun _ _ _ _ => rfl) hc hd
  · exact neB h5 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h6 (fun _ _ _ _ => rfl) hc hd
  · exact neB h7 (fun _ _ _ _ => rfl) hc hd
  · exact neB h8 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h9 (fun _ _ _ _ => rfl) hc hd
  · exact neB h10 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersB (m : ℕ) : (blockersB m).Nodup := by
  obtain ⟨h1, h2, -⟩ := chk_sepB
  rw [blockersB, List.nodup_append]
  refine ⟨nodup_famB (List.nodup_singleton _) h1 m, List.nodup_singleton _, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton] at hd
  exact neB h2 (fun _ _ _ _ => rfl) (inB_fam hc)
    (inB_zero (by rw [hd]; exact List.mem_singleton_self _))

theorem nodup_cellsWB (m : ℕ) : (cellsWB m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepB
  obtain ⟨-, -, -, nB, nP, nS⟩ := chk_nodup
  rw [cellsWB, List.nodup_append, List.nodup_append, List.nodup_append]
  have hX : ∀ {c}, c ∈ [cprimeIn.cell] → InB [cprimeIn.cell] (· = 0) c := fun h => inB_zero h
  refine ⟨⟨⟨nB.map (addCell_injective _), nodup_famB nP h14 m, ?_⟩, nS, ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro c hc d hd
    exact neB h11 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inB_single hc) (inB_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neB h12 (fun _ _ _ _ => rfl) (inB_single hc) (inB_zero hd)
    · exact neB h15 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_fam hc) (inB_zero hd)
  · intro c hc d hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact neB h13 (fun _ _ _ _ => rfl) (inB_single hc) (hX hd)
    · exact neB h16 (fun _ _ _ _ => rfl) (inB_fam hc) (hX hd)
    · exact neB h17 (fun _ _ _ _ => rfl) (inB_zero hc) (hX hd)

/-- **The blockers and the cells of the walk (with the C' entry) are pairwise
distinct.** -/
theorem nodup_all (n m : ℕ) :
    (blockers n m ++ (walk n m ++ [cprimeIn]).map Entry.cell).Nodup := by
  rw [walk_cells, blockers, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_blockersA n m, nodup_blockersB m, ?_⟩,
    ⟨nodup_cellsWA n m, nodup_cellsWB m, ?_⟩, ?_⟩
  · intro c hc d hd
    exact cross_ne (Or.inl hc) (Or.inl hd)
  · intro c hc d hd
    exact cross_ne (Or.inr hc) (Or.inr hd)
  · intro c hc d hd
    rw [List.mem_append] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sepAA hc hd
    · exact cross_ne (Or.inl hc) (Or.inr hd)
    · exact (cross_ne (Or.inr hd) (Or.inl hc)).symm
    · exact sepBB hc hd

/-- **Weakening of a route certificate.**  A certificate from the occupied set
`occ` stays valid from a larger set `occ'` as long as no later route cell is in
`occ'` without being in `occ`. -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (Position 3 × PhysicalTile)) (occ occ' : Finset (Position 3)),
      RouteOK S portIndex occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S portIndex occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`: the first piece
is checked up to `h`, the rest from `h` with the first piece's cells occupied. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (Position 3 × PhysicalTile)) (h : Position 3 × PhysicalTile)
      (rest : List (Position 3 × PhysicalTile)) (occ : Finset (Position 3)),
      RouteOK S portIndex occ (p ++ [h]) → RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S portIndex occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S portIndex occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S portIndex occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      have := routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)
      exact this

theorem Fresh.next {occ : Finset (Position 3)} {p : List (Position 3 × PhysicalTile)}
    {h : Position 3 × PhysicalTile} {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

/-- One step of the descent: a locally checked piece `p` handing off to `h`,
followed by a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (Position 3 × PhysicalTile)} {h : Position 3 × PhysicalTile}
    {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S portIndex loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S portIndex occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

theorem mv_append (a b : List Entry) : mv (a ++ b) = mv a ++ mv b := List.map_append

theorem mv_atL_snoc (v : Cell) (L : List Entry) (e : Entry) :
    mv (atL v (L ++ [e])) = mv (atL v L) ++ [decodeEntry (atE v e)] := by
  simp [mv, atL]

/-- **A kernel-checked template, translated to an anchor**, is a route
certificate from its translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics) (v : Cell)
    (blk : List Cell) (L : List Entry) (h : rawRouteCheck blk L = true) :
    RouteOK S portIndex ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _ (rawRouteCheck_sound S hphysics L blk h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : (L.map decodeEntry).map (translateMove (cellPos v)) = mv (atL v L) := by
    simp [mv, atL, List.map_map, Function.comp_def, decode_atE]
  rw [e1, e2] at h1
  exact h1

theorem mem_cellsOf_atL {v : Cell} {L : List Entry} {c : Cell} (hc : c ∈ L.map Entry.cell) :
    cellPos (addCell v c) ∈ cellsOf (mv (atL v L)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rw [cellsOf, List.mem_toFinset]
  show _ ∈ ((L.map (atE v)).map decodeEntry).map Prod.fst
  exact List.mem_map.mpr ⟨decodeEntry (atE v e),
    List.mem_map.mpr ⟨atE v e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

theorem chk_start (final : Bool) :
    rawRouteCheck [claimCell, aReader final] (startT ++ ainFork ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem eq_cons_of_head {L : List Entry} {a : Entry} (h : L.head? = some a) :
    L = a :: L.tail := by
  cases L with
  | nil => simp at h
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, List.tail_cons]

theorem chk_heads :
    acontT = atE (32, 0, 0) aContExit :: acontT.tail ∧
    astopT = aStopExit :: astopT.tail ∧
    bcontT = atE (0, 17, 0) bContExit :: bcontT.tail ∧
    bstopT = bStopExit :: bstopT.tail ∧
    forkA ∈ ainFork.map Entry.cell ∧ forkB ∈ binFork.map Entry.cell := by
  have hf : forkA ∈ polyline ainCorners ∧ forkB ∈ polyline binCorners := by
    decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := templates_rule
  rw [ainFork_cells, binFork_cells]
  exact ⟨eq_cons_of_head h1, eq_cons_of_head h2, eq_cons_of_head h3, eq_cons_of_head h4,
    hf.1, hf.2⟩

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem aAnchor_step (m i : ℕ) : addCell (aAnchor m i) (32, 0, 0) =
    aAnchor m ((i + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, aAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem sa_succ (m j : ℕ) :
    addCell (aAnchor m ((j + 1 : ℕ) : ℤ)) saCell = addCell (aAnchor m j) saNext := by
  ext <;> simp [addCell, aAnchor, saCell, saNext, Nat.cast_add, Nat.cast_one]; ring

theorem sb_succ (j : ℕ) :
    addCell (bAnchor ((j + 1 : ℕ) : ℤ)) sbCell = addCell (bAnchor j) sbNext := by
  ext <;> simp [addCell, bAnchor, sbCell, sbNext, Nat.cast_add, Nat.cast_one]; ring

theorem RA_zero (m : ℕ) : RA m 0 = RM m := by simp [RA, aTail, mv]

theorem RA_succ (m i : ℕ) : RA m (i + 1) = mv (atL (aAnchor m i) aPeriod) ++ RA m i := by
  simp [RA, aTail, mv_append, List.append_assoc]

theorem RM_head (m : ℕ) :
    ∃ rest, RM m = decodeEntry (atE (aAnchor m 0) (aExit true)) :: rest := by
  refine ⟨mv (atL (bAnchor m) (astopT.tail ++ binFork)) ++ RB m, ?_⟩
  rw [RM, aExit, if_pos rfl, ← bAnchor_eq_aAnchor]
  conv_lhs => rw [chk_heads.2.1]
  simp [mv, atL]

theorem RA_head_succ (m i : ℕ) :
    ∃ rest, RA m (i + 1) = decodeEntry (atE (aAnchor m ((i + 1 : ℕ) : ℤ)) (aExit false)) ::
        rest := by
  refine ⟨mv (atL (aAnchor m i) acontT.tail) ++ mv (atL (aAnchor m i) ainFork) ++ RA m i, ?_⟩
  rw [RA_succ, aPeriod, aExit, if_neg Bool.false_ne_true, ← aAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.1]
  simp [mv, atL, List.append_assoc]

theorem RA_head (m : ℕ) : ∀ i : ℕ,
    ∃ rest, RA m i = decodeEntry (atE (aAnchor m i) (aExit (decide (i = 0)))) :: rest
  | 0 => by
      obtain ⟨rest, h⟩ := RM_head m
      exact ⟨rest, by rw [RA_zero, h]; rfl⟩
  | i + 1 => by
      obtain ⟨rest, h⟩ := RA_head_succ m i
      exact ⟨rest, by rw [h]; rfl⟩

theorem subset_pair {v : Cell} {c₁ c₂ : Cell} {occ : Finset (Position 3)}
    (h₁ : cellPos (addCell v c₁) ∈ occ) (h₂ : cellPos (addCell v c₂) ∈ occ) :
    ([c₁, c₂].map fun c => cellPos (addCell v c)).toFinset ⊆ occ := by
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem blk_claim (n m : ℕ) : addCell (aAnchor m n) claimCell ∈ blockers n m :=
  List.mem_append_left _ List.mem_cons_self

theorem blk_ca (n m : ℕ) : addCell (aAnchor m 0) caCell ∈ blockers n m :=
  List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_singleton_self _)))

theorem blk_sa (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    addCell (aAnchor m j) saCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sa_succ]
  refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  exact (mem_famA m [saNext] _ n).mpr ⟨j', by omega, saNext, List.mem_singleton_self _, rfl⟩

theorem blk_cb (n m : ℕ) : cbCell ∈ blockers n m :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem blk_sb (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ m) :
    addCell (bAnchor j) sbCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sb_succ]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  exact (mem_famB [sbNext] _ m).mpr ⟨j', by omega, sbNext, List.mem_singleton_self _, rfl⟩

theorem walk_split (n m : ℕ) :
    mv (walk n m) ++ [decodeEntry cprimeIn] = mv (atL (aAnchor m n) (startT ++ ainFork)) ++
        RA m n := by
  simp [walk, RA, RM, RB, mv_append, List.append_assoc]

theorem map_fst_mv (L : List Entry) : (mv L).map Prod.fst = (L.map Entry.cell).map cellPos := by
  simp [mv, decodeEntry, List.map_map, Function.comp_def]

/-- The walk with its C' entry is fresh for the blocker set. -/
theorem walk_fresh (n m : ℕ) :
    Fresh (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hall := nodup_all n m
  rw [List.nodup_append] at hall
  obtain ⟨-, hw, hsep⟩ := hall
  have e : mv (walk n m) ++ [decodeEntry cprimeIn] = mv (walk n m ++ [cprimeIn]) := by
    simp [mv]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [map_fst_mv]
    exact hw.map cellPos_injective
  · intro x hx hmem
    unfold mv at hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    exact hsep c hc e'.cell (List.mem_map_of_mem he') (cellPos_injective hce)

/-- **The whole-stock route certificate of the winner return.** -/
theorem walk_routeOK (S : System 3 Label) (hphysics : S.glue = physics) (n m : ℕ) :
    RouteOK S portIndex (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hF := walk_fresh n m
  obtain ⟨rest, hhead⟩ := RA_head m n
  have hloc := local_at S hphysics (aAnchor m n) _ _ (chk_start (decide (n = 0)))
  rw [mv_atL_snoc] at hloc
  rw [walk_split, hhead] at hF ⊢
  refine route_step S hF hloc (subset_pair (mem_blockerSet (blk_claim n m)) ?_) ?_
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simpa [aReader] using mem_blockerSet (blk_ca 0 m)
    · have hne : decide (n = 0) = false := by simp; omega
      rw [hne, aReader, if_neg Bool.false_ne_true]
      exact mem_blockerSet (blk_sa n m n hpos le_rfl)
  · rw [← hhead]
    refine routeA S hphysics m n _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_ ?_ ?_
    · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
        rw [List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.1))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sa n m j h1 (by omega)))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_ca n m))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sb n m j h1 h2))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_cb n m))

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Return.RetNativeJ
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetNativeJ

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

section Source

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem refRet_tileSet : refRet.tileSet = tileSet := rfl

/-- The certificate of the walk in the reference system. -/
theorem retRoute_ok (n m : ℕ) : RouteOK refRet portIndex (blockerSet n m) (retRoute n m) :=
  walk_routeOK refRet rfl n m

end Source

section JForm

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L']

end JForm

section Frame

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race (Race55Source.zp)

end Frame

end Tile.Construction.Return.RetNativeJ



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by
  intro e he
  have hr : e.row ∈ Tile.Construction.Return.WinnerReturnForced.startRows := by
    rw [← Tile.Construction.Return.WinnerReturnForced.startT_rows]
    exact List.mem_map_of_mem he
  have h : ∀ r ∈ Tile.Construction.Return.WinnerReturnForced.startRows, r < 305 := by decide +kernel
  exact h _ hr

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Gadgets.CertifiedRouteFromRouteOK

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Every reference RET-route tile is one of its installed source rows. -/
theorem ret_reference_mem_proof (n m : Nat) :
    ∀ a ∈ Tile.Construction.Return.RetNativeJ.retRoute n m,
      a.2 ∈ Tile.Construction.Return.Generated.tileSet := by
  let first := Tile.Construction.Return.Generated.decodeEntry
    (Tile.Construction.Return.WinnerReturnForced.atE
        (Tile.Construction.Return.WinnerReturnForced.aAnchor m n)
        Tile.Construction.Return.WinnerReturnForced.startHead)
  obtain ⟨rest, hr⟩ : ∃ rest, Tile.Construction.Return.RetNativeJ.retRoute n m = first :: rest := by
    unfold Tile.Construction.Return.RetNativeJ.retRoute
        Tile.Construction.Return.WinnerReturnForced.mv
    rw [Tile.Construction.Return.WinnerReturnForced.walk_cons']
    exact ⟨_, rfl⟩
  have hc := Tile.Construction.Return.RetNativeJ.retRoute_ok n m
  rw [hr] at hc
  have hf : first.2 ∈ Tile.Construction.Return.RetNativeJ.refRet.tileSet := by
    change Tile.Construction.Return.Generated.inventoryTileAt
        Tile.Construction.Return.WinnerReturnForced.startHead.row ∈
      Tile.Construction.Return.Generated.tileSet
    have head_mem : Tile.Construction.Return.WinnerReturnForced.startHead ∈
        Tile.Construction.Return.Generated.startT := by
      rw [Tile.Construction.Return.WinnerReturnForced.startT_cons]
      exact List.mem_cons_self ..
    exact Tile.Construction.Return.Generated.inventoryTileAt_mem _
        (Tile.Construction.Return.RetRows.start_row_lt _ head_mem)
  have hm := routeOK_tiles_mem Tile.Construction.Return.RetNativeJ.refRet
      Tile.Construction.Return.Generated.portIndex
    (by rw [Tile.Construction.Return.RetNativeJ.refRet_tileSet]; exact
            Tile.Construction.Return.Generated.portIndex_check)
    _ first rest hf hc
  rw [hr]
  exact hm

end

end Tile.Construction.Intake.PreEntryScript



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.PreEntryScript in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
theorem solution :
    ∀ (n m : Nat),
    ∀ a ∈ Tile.Construction.Return.RetNativeJ.retRoute n m,
      a.2 ∈ Tile.Construction.Return.Generated.tileSet :=
  @Tile.Construction.Intake.PreEntryScript.ret_reference_mem_proof
end
