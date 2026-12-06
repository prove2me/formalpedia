-- Prove2me | solution 1 for Tile.Construction.Return.RetRows.ret_lt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:53:13.527667+00:00
-- url     : https://prove2.me/submissions/e56cf701-aebf-4498-a397-2cd1fadf6ccd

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
import Mathlib.Tactic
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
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
import Mathlib.Data.Countable.Basic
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
import Mathlib.Data.Fintype.Card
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
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.Bits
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
import Mathlib.Tactic.DeriveFintype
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
import Definitions.hex_de.hex_d3.Def_Tile_Construction_Return_RetResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem expectedCodes_size (direction : Direction 3) :
    (expectedCodes direction).size = stockCount := by
  simp [expectedCodes, tileRows_length]

/-- A row in a receiver bucket is a stock row. -/
theorem lt_of_mem_directionRows {d : Direction 3} {c i : Nat}
    (h : i ∈ indexBucket (directionRows d) c) : i < stockCount := by
  obtain ⟨-, hi⟩ := (mem_bucketsOf (expectedCodes d) (labelCount + 1) c i).1 h
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hi
  rw [← expectedCodes_size d]
  exact hlt

/-- A receiver row of a face is a stock row. -/
theorem lt_of_mem_receiverIndices {t : PhysicalTile} {d : Direction 3} {i : Nat}
    (h : i ∈ receiverIndices t d) : i < stockCount := by
  unfold receiverIndices at h
  split at h
  · simp at h
  · exact lt_of_mem_directionRows h

/-- **Every entry after the first of a passing route check is a stock row**: it is the unique
receiver of its predecessor's face. -/
theorem rawRouteCheck_rows : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = true → ∀ e ∈ route.tail, e.row < stockCount
  | _, [], _ => by simp
  | _, [_], _ => by simp
  | occupied, current :: next :: rest, h => by
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨-, -⟩, hrecv⟩, -⟩, hrest⟩ := h
      intro e he
      simp only [List.tail_cons, List.mem_cons] at he
      rcases he with he | he
      · rw [he]
        have hm : next.row ∈ receiverIndices (inventoryTileAt current.row)
            (cellDir current.cell next.cell) := by
          rw [hrecv]
          simp
        exact lt_of_mem_receiverIndices hm
      · exact rawRouteCheck_rows _ _ hrest e he

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem startT_cons : startT = startHead :: startT.tail := (rfl)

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

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem aExit_false : aExit false = aContExit := if_neg Bool.false_ne_true

theorem aExit_true : aExit true = aStopExit := if_pos (Eq.refl true)

theorem bExit_false : bExit false = bContExit := if_neg Bool.false_ne_true

theorem bExit_true : bExit true = bStopExit := if_pos (Eq.refl true)

/-- Translation keeps the stock row. -/
theorem atE_row (v : Cell) (e : Entry) : (atE v e).row = e.row := by
  simp only [atE, Entry.row]

theorem chk_start (final : Bool) :
    rawRouteCheck [claimCell, aReader final] (startT ++ ainFork ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_aPeriod (final : Bool) :
    rawRouteCheck [forkAPrev, aReader final] (aPeriod ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_mid (final : Bool) :
    rawRouteCheck [forkA, bReader final] (astopT ++ binFork ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_bPeriod (final : Bool) :
    rawRouteCheck [forkBPrev, bReader final] (bPeriod ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_end : rawRouteCheck [forkB] (bstopT ++ [cprimeIn]) = true := by
  decide +kernel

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

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Return.RetResidue (fS)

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

theorem mem_tail_of_right {A B : List Entry} {e : Entry} (hA : A ≠ []) (he : e ∈ B) :
    e ∈ (A ++ B).tail := by
  cases A with
  | nil => exact absurd (Eq.refl _) hA
  | cons a t =>
    simp only [List.cons_append, List.tail_cons]
    exact List.mem_append_right t he

theorem mem_tail_of_left {A B : List Entry} {e : Entry} (he : e ∈ A.tail) :
    e ∈ (A ++ B).tail := by
  cases A with
  | nil => simp at he
  | cons a t =>
    simp only [List.cons_append, List.tail_cons] at he ⊢
    exact List.mem_append_left B he

theorem append_ne_nil {A B : List Entry} (hA : A ≠ []) : A ++ B ≠ [] := by
  cases A with
  | nil => exact absurd (Eq.refl _) hA
  | cons a t => exact List.cons_ne_nil _ _

theorem ne_nil_of_eq_cons {A : List Entry} {a : Entry} (h : A = a :: A.tail) : A ≠ [] := by
  rw [h]
  exact List.cons_ne_nil _ _

/-- **Every template row is a stock row**: each template entry after the claim's neighbour is
the unique receiver of its predecessor along one of the checked route pieces
(`Tile.Construction.Return.Generated.rawRouteCheck_rows`). -/
theorem ret_lt_proof : ∀ r ∈ retRows, r < 305 := by
  have hSc := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start false)
  have hSs := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start true)
  have hA := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_aPeriod false)
  have hMc := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_mid false)
  have hMs := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_mid true)
  have hB := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_bPeriod false)
  have hE := Tile.Construction.Return.Generated.rawRouteCheck_rows _ _
      Tile.Construction.Return.WinnerReturnForced.chk_end
  obtain ⟨hac, has, hbc, hbs, -, -⟩ := Tile.Construction.Return.WinnerReturnForced.chk_heads
  have nS : startT ≠ [] := ne_nil_of_eq_cons Tile.Construction.Return.WinnerReturnForced.startT_cons
  have nSA : startT ++ Tile.Construction.Return.Generated.ainFork ≠ [] := append_ne_nil nS
  have nAs : Tile.Construction.Return.Generated.astopT ≠ [] := ne_nil_of_eq_cons has
  have nM : Tile.Construction.Return.Generated.astopT ++
      Tile.Construction.Return.Generated.binFork ≠ [] :=
    append_ne_nil nAs
  have ain : ∀ e ∈ Tile.Construction.Return.Generated.ainFork, e.row < 305 := fun e he =>
    hSc e (mem_tail_of_left (mem_tail_of_right nS he))
  have bin : ∀ e ∈ Tile.Construction.Return.Generated.binFork, e.row < 305 := fun e he =>
    hMc e (mem_tail_of_left (mem_tail_of_right nAs he))
  intro r hr
  unfold Tile.Construction.Return.RetNativeJ.retRows at hr
  obtain ⟨e, he, hre⟩ := List.mem_map.mp hr
  rw [← hre]
  simp only [List.mem_append] at he
  rcases he with (((((he | he) | he) | he) | he) | he) | he
  · exact start_row_lt e he
  · exact ain e he
  · unfold Tile.Construction.Return.WinnerReturnForced.aPeriod at he
    rcases List.mem_append.mp he with he | he
    · rw [hac] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he, Tile.Construction.Return.WinnerReturnForced.atE_row, ← Tile.Construction.Return.WinnerReturnForced.aExit_false]
        exact hSc _ (mem_tail_of_right nSA (List.mem_singleton_self _))
      · exact hA e (mem_tail_of_left (mem_tail_of_left he))
    · exact ain e he
  · rw [has] at he
    rcases List.mem_cons.mp he with he | he
    · rw [he, ← Tile.Construction.Return.WinnerReturnForced.aExit_true]
      exact hSs _ (mem_tail_of_right nSA (List.mem_singleton_self _))
    · exact hMc e (mem_tail_of_left (mem_tail_of_left he))
  · exact bin e he
  · unfold Tile.Construction.Return.WinnerReturnForced.bPeriod at he
    rcases List.mem_append.mp he with he | he
    · rw [hbc] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he, Tile.Construction.Return.WinnerReturnForced.atE_row, ← Tile.Construction.Return.WinnerReturnForced.bExit_false]
        exact hMc _ (mem_tail_of_right nM (List.mem_singleton_self _))
      · exact hB e (mem_tail_of_left (mem_tail_of_left he))
    · exact bin e he
  · rw [hbs] at he
    rcases List.mem_cons.mp he with he | he
    · rw [he, ← Tile.Construction.Return.WinnerReturnForced.bExit_true]
      exact hMs _ (mem_tail_of_right nM (List.mem_singleton_self _))
    · exact hE e (mem_tail_of_left he)

end Tile.Construction.Return.RetRows



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.RetRows in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry) in
open Tile.Construction.Return.WinnerReturnForced (startHead) in
open Tile.Construction.Return.RetNativeJ (retRows rotD fN) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily) in
open Tile.Construction.Native.QT (rhoPow) in
theorem solution :
    ∀ r ∈ retRows, r < 305 :=
  @Tile.Construction.Return.RetRows.ret_lt_proof
end
