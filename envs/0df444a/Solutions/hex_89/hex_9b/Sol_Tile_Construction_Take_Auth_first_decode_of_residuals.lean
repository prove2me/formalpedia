-- Prove2me | solution 1 for Tile.Construction.Take.Auth.first_decode_of_residuals
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T23:17:33.504117+00:00
-- url     : https://prove2.me/submissions/9a72fd5f-f6be-4bfb-93d1-f428d7f3e56d

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
import Definitions.hex_b7.hex_d0.Def_Tile_ATAM_PredecessorClosed
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_c9.hex_fd.Def_Tile_Construction_Select_Take
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Definitions.hex_b0.hex_9b.Def_Tile_ATAM_PredecessorHeld
import Definitions.hex_7d.hex_eb.Def_Tile_Blocks_Representation_part2
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Init.Data.Nat.Basic
import Init.Data.Repr
import Mathlib.Tactic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.String.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Util
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.NormNum.Result
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Ext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Pi
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.RelClasses
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Blocks.Index
section

namespace Tile

namespace Blocks

@[simp]
theorem offset_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) :
    offset scale (cellOf scale q r) = r := by
  funext i
  apply Fin.ext
  change (Int.emod
      (scaleInt scale * q i + ((r i : ℕ) : ℤ))
      (scaleInt scale)).toNat = r i
  rw [(ediv_emod_cell scale (q i) (r i)).2]
  simp

theorem cellOf_injective {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) :
    Function.Injective (cellOf scale q) := by
  intro r s h
  have := congrArg (offset scale) h
  simpa using this

end Blocks

end Tile



end

-- source: Tile.Blocks.Content
section

namespace Tile

namespace Blocks

/-- Looking up a cell through its own block address recovers its physical
payload. -/
theorem extract_address {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) :
    extract scale c (blockIndex scale p) (offset scale p) = c p := by
  rw [extract_apply, cellOf_address]

end Blocks

namespace Configuration.OmegaChain

end Configuration.OmegaChain

end Tile



end

-- source: Tile.ATAM.SingleFaceSupport
section

set_option autoImplicit false

namespace Tile

namespace ATAM

open Tile.Geometry

variable {d : ℕ} {PortState : Type*}

/-- One occupied neighbour forming a positive bond already reaches temperature
one. -/
theorem enabledAt_one_of_neighbour (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (p : Position d)
    (tile neighbour : TileType d PortState) (e : Direction d)
    (hvac : Configuration.Vacant assembly p)
    (hnbr : assembly (Position.translate e.step p) = some neighbour)
    (hbond : 0 < bondStrength law tile neighbour e) :
    EnabledAt 1 law assembly p tile := by
  refine (enabledAt_one_iff law assembly p tile).mpr ⟨hvac, e, ?_⟩
  show 0 < contribution law assembly p tile e
  unfold contribution
  rw [hnbr]
  exact hbond

variable {Label : Type*} [DecidableEq Label]

/-- **A rung is placed by the rung below it.**  Stock, temperature, one
occupied neighbour and a positive bond across the shared face: that is the whole
of a temperature-one attachment. -/
theorem canAttach_of_neighbour {S : System d Label} (before : S.State)
    (p : Position d) (tile neighbour : TileType d (GluePort Label))
    (e : Direction d)
    (hstock : tile ∈ S.tileSet)
    (htemperature : S.temperature = 1)
    (hvac : Configuration.Vacant before.1 p)
    (hnbr : before.1 (Position.translate e.step p) = some neighbour)
    (hbond : 0 < bondStrength S.glue.interactionLaw tile neighbour e) :
    S.CanAttach before p tile := by
  refine ⟨hstock, ?_⟩
  rw [htemperature]
  exact enabledAt_one_of_neighbour S.glue.interactionLaw before.1 p tile
    neighbour e hvac hnbr hbond

end ATAM

end Tile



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

-- source: Tile.ATAM.PredecessorClosed
section

set_option autoImplicit false

namespace Tile.ATAM.System

open Tile.ATAM

open Tile.Geometry

variable {d : ℕ} {Label Role : Type*} [DecidableEq Label]

theorem translate_step_opposite
    (direction : Direction d) (position : Position d) :
    Position.translate direction.opposite.step
        (Position.translate direction.step position) = position := by
  funext axis
  rw [Position.translate_apply, Position.translate_apply,
    Direction.step_opposite]
  simp

/-- One attaching protocol node already has its predecessor occupied.  The
backwards-child case contradicts vacancy of the proposed node cell. -/
theorem predecessor_occupied_of_canAttach
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before : S.State} {position : Position d} {role : Role}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hattach : S.CanAttach before position (tileOf role)) :
    before.1
        (Position.translate (predecessorDirection role).step position) ≠ none := by
  rcases S.exists_supporting_neighbour hattach with
    ⟨direction, neighbour, hneighbour, hpositive⟩
  have hneighbourMem : neighbour ∈ S.tileSet :=
    before.2.1 _ neighbour hneighbour
  rcases horiented role neighbour direction hneighbourMem hpositive with
    hpredecessor | ⟨child, htile, hchildDirection⟩
  · rw [← hpredecessor]
    exact fun hnone => by rw [hneighbour] at hnone; cases hnone
  · have hchildValue : before.1
        (Position.translate direction.step position) = some (tileOf child) := by
      rw [hneighbour, htile]
    have hchildBack := hclosed _ child hchildValue
    have hback :
        Position.translate (predecessorDirection child).step
            (Position.translate direction.step position) = position := by
      rw [← hchildDirection]
      exact translate_step_opposite direction position
    rw [hback] at hchildBack
    exact absurd hattach.2.1 hchildBack

/-- One standard aTAM step preserves predecessor closure. -/
theorem PredecessorClosed.oneStep
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hone : S.OneStep before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  rcases (S.oneStep_iff_exists_canAttach before after).mp hone with
    ⟨eventPosition, eventTile, hattach, rfl⟩
  intro position role hvalue
  rw [S.attachState_val before eventPosition eventTile hattach] at hvalue ⊢
  by_cases hposition : position = eventPosition
  · subst position
    rw [Configuration.place_same] at hvalue
    have htile : eventTile = tileOf role := Option.some.inj hvalue
    subst eventTile
    have hbefore := predecessor_occupied_of_canAttach S tileOf
      predecessorDirection horiented hclosed hattach
    have hne :
        Position.translate (predecessorDirection role).step eventPosition ≠
          eventPosition := by
      intro heq
      rw [heq] at hbefore
      exact hbefore hattach.2.1
    rw [Configuration.place_of_ne _ _ hne]
    exact hbefore
  · rw [Configuration.place_of_ne _ _ hposition] at hvalue
    have hbefore := hclosed position role hvalue
    by_cases hpredecessor :
        Position.translate (predecessorDirection role).step position =
          eventPosition
    · rw [hpredecessor, Configuration.place_same]
      simp
    · rw [Configuration.place_of_ne _ _ hpredecessor]
      exact hbefore

/-- Predecessor closure survives a finite production. -/
theorem PredecessorClosed.finiteProduces
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    {before after : S.State}
    (hclosed : PredecessorClosed tileOf predecessorDirection before.1)
    (hproduces : S.FiniteProduces before after) :
    PredecessorClosed tileOf predecessorDirection after.1 := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hclosed
  | tail _ hone ih =>
      exact PredecessorClosed.oneStep S tileOf predecessorDirection
        horiented ih hone

/-- A pointwise-union omega limit inherits predecessor closure from all finite
stages: both the node and its occupied predecessor have finite birth stages. -/
theorem PredecessorClosed.omegaLimit
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    {initial : S.State} (run : S.OmegaSequence initial)
    (hstages : ∀ stage,
      PredecessorClosed tileOf predecessorDirection (run.state stage).1) :
    PredecessorClosed tileOf predecessorDirection (run.limitRaw S) := by
  intro position role hvalue
  rcases (run.limitRaw_eq_some_iff S position (tileOf role)).mp hvalue with
    ⟨stage, hstage⟩
  have hpredecessor := hstages stage position role hstage
  cases hsource : (run.state stage).1
      (Position.translate (predecessorDirection role).step position) with
  | none => exact absurd hsource hpredecessor
  | some tile =>
      have hlimit := run.stage_le_limitRaw S stage _ tile hsource
      rw [hlimit]
      simp

/-- Seed predecessor closure plus the finite orientation classifier holds in
every finite- or omega-produced assembly. -/
theorem predecessorClosed_of_producible
    (S : System d Label)
    (tileOf : Role → TileType d (GluePort Label))
    (predecessorDirection : Role → Direction d)
    (horiented : PositiveNeighbourOriented S tileOf predecessorDirection)
    (hseed : PredecessorClosed tileOf predecessorDirection S.seedState.1)
    {assembly : S.State}
    (hproducible : S.Produces S.seedState assembly) :
    PredecessorClosed tileOf predecessorDirection assembly.1 := by
  rcases hproducible with hfinite | homega
  · exact hseed.finiteProduces S tileOf predecessorDirection
      horiented hfinite
  · rcases homega with ⟨run, hresult⟩
    subst assembly
    apply PredecessorClosed.omegaLimit S tileOf predecessorDirection run
    intro stage
    exact hseed.finiteProduces S tileOf predecessorDirection horiented
      (omega_stage_finiteProduces S run stage)

end Tile.ATAM.System



end

-- source: Tile.Blocks.BlockLocality
section

set_option autoImplicit false

namespace Tile.Blocks

open ATAM

/-- Extracting the unique Euclidean owner block after one physical placement
is exactly the old owner-block content with the owner offset overwritten by
the placed payload.

No freshness hypothesis is needed: this is a statement about
`Configuration.place`, not yet about a genuine growth step. -/
theorem extract_place_owner
    {d : ℕ} {payload : Type*}
    (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) :
    Blocks.extract scale (c.place p value) (Blocks.blockIndex scale p) =
      (Blocks.extract scale c (Blocks.blockIndex scale p)).place
        (Blocks.offset scale p) value := by
  funext r
  change
    (c.place p value)
        (Blocks.cellOf scale (Blocks.blockIndex scale p) r) =
      ((Blocks.extract scale c (Blocks.blockIndex scale p)).place
        (Blocks.offset scale p) value) r
  by_cases hr : r = Blocks.offset scale p
  · subst r
    rw [Blocks.cellOf_address]
    simp only [Configuration.place_same]
  · have hcell :
        Blocks.cellOf scale (Blocks.blockIndex scale p) r ≠ p := by
      intro h
      apply hr
      have hoffset := congrArg (Blocks.offset scale) h
      simpa using hoffset
    rw [Configuration.place_of_ne c value hcell,
      Configuration.place_of_ne
        (Blocks.extract scale c (Blocks.blockIndex scale p)) value hr]
    exact (Blocks.extract_apply scale c
      (Blocks.blockIndex scale p) r).symm

/-- The raw `after` assembly of a real `OneStepEvent` is literally the raw
`before` assembly with the event's advertised cell placed.

This is only an adapter to the existing `OneStepEvent.after_eq` and
`System.attachState_val`; no second event notion is introduced. -/
theorem event_after_raw_eq_place
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (event : System.OneStepEvent S before after) :
    after.1 = before.1.place event.position event.tile := by
  have hraw :
      after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
    congrArg (fun state : S.State => state.1) event.after_eq
  calc
    after.1 =
        (S.attachState before event.position event.tile event.canAttach).1 :=
      hraw
    _ = before.1.place event.position event.tile :=
      S.attachState_val before event.position event.tile event.canAttach

/-- Exact content equation for the owner macroblock of a genuine one-step
event. -/
theorem extract_ownerBlock
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (event : System.OneStepEvent S before after) :
    Blocks.extract scale after.1 (ownerBlock scale event) =
      (Blocks.extract scale before.1 (ownerBlock scale event)).place
        (Blocks.offset scale event.position) event.tile := by
  rw [event_after_raw_eq_place event]
  simpa [ownerBlock] using
    extract_place_owner scale before.1 event.position event.tile

/-- Every represented target coordinate whose embedded macroblock is not the
event owner is unchanged. -/
theorem represented_off_ownerBlock
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    (q : Geometry.Position targetDim)
    (hblock : ownerBlock scale event ≠ slice.embed q) :
    R.represented slice after.1 q = R.represented slice before.1 q := by
  rw [event_after_raw_eq_place event]
  exact represented_place_of_blockIndex_ne
    R slice before.1 event.position event.tile q
      (by simpa [ownerBlock] using hblock)

/-- Every represented coordinate changed by a genuine one-step event embeds to
that event's owner block. -/
theorem changed_represented_maps_to_ownerBlock
    {d targetDim : ℕ} {Label : Type*} [DecidableEq Label]
    {targetTile : Type*}
    {S : System d Label} {before after : S.State}
    (scale : ℕ+)
    (R : Blocks.Representation d targetDim scale
      (TileType d (GluePort Label)) targetTile)
    (slice : Blocks.SliceEmbedding targetDim d)
    (event : System.OneStepEvent S before after)
    (q : Geometry.Position targetDim)
    (hchange :
      R.represented slice after.1 q ≠ R.represented slice before.1 q) :
    slice.embed q = ownerBlock scale event := by
  by_contra hne
  apply hchange
  exact represented_off_ownerBlock scale R slice event q (Ne.symm hne)

end Tile.Blocks



end

-- source: Tile.Construction.Encoding.SideEncoder
section

set_option autoImplicit false

namespace Tile.Construction.Encoding.SideEncoder

open ATAM Geometry Simulation

variable {targetDim : ℕ}

variable (code : CanonicalTargetCode targetDim)

/-- The decoded inventory is exactly the image of the index enumeration. -/
theorem mem_tileFinset_iff (t : TargetTile code) :
    t ∈ code.tileFinset ↔ ∃ j : Fin code.tiles.length, tileAt code j = t := by
  simp only [CanonicalTargetCode.tileFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨tc, htc, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htc
    exact ⟨⟨i, hi⟩, congrArg code.decodeTile hget⟩
  · rintro ⟨j, rfl⟩
    exact ⟨code.tiles[(j : ℕ)]'j.isLt, List.getElem_mem j.isLt, rfl⟩

/-- Every enumerated index decodes into the inventory. -/
theorem tileAt_mem_tileFinset (j : Fin code.tiles.length) :
    tileAt code j ∈ code.tileFinset :=
  (mem_tileFinset_iff code (tileAt code j)).mpr ⟨j, rfl⟩

variable (hcode : code.Valid) (t' : TargetTile code) (e : Direction targetDim)

/-- `Binds` is by definition the positive-bond condition. -/
theorem binds_iff (t : TargetTile code) :
    Binds code hcode t' e t ↔
      0 < bondStrength (code.system hcode).glue.interactionLaw t t' e :=
  Iff.rfl

/-- Raw membership in the binding set. -/
theorem mem_bindingSet (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ code.tileFinset ∧ Binds code hcode t' e t := by
  simp only [bindingSet, Finset.mem_filter]

/-- Membership in the binding set, in exactly the shape of the
`SupertileSemantics.bindingSet_spec` field. -/
theorem mem_bindingSet_iff (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ (code.system hcode).tileSet ∧
        0 < bondStrength (code.system hcode).glue.interactionLaw t t' e := by
  simp only [mem_bindingSet, CanonicalTargetCode.system_tileSet, binds_iff]

/-- **H3's target-side clause.**  A member of the binding set of `t'` across
`e` is an inventory tile of the packaged target system that bonds positively to
`t'` across `e`.  This is the `SupertileSemantics.bindingSet_spec` field with
`e := sideDir s`. -/
theorem bindingSet_spec (t : TargetTile code)
    (h : t ∈ bindingSet code hcode t' e) :
    t ∈ (code.system hcode).tileSet ∧
      0 < bondStrength (code.system hcode).glue.interactionLaw t t' e :=
  (mem_bindingSet_iff code hcode t' e t).mp h

/-- `n` marks exactly the non-binders. -/
theorem markAt_eq_n_iff (j : Fin code.tiles.length) :
    markAt code hcode t' e j = Mark.n ↔
      ¬ Binds code hcode t' e (tileAt code j) := by
  unfold markAt
  by_cases h : Binds code hcode t' e (tileAt code j) <;>
    by_cases h2 : LaterBinds code hcode t' e j <;> simp [h, h2]

end Tile.Construction.Encoding.SideEncoder



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem count_live_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by simp [flagSyms, count_live_flagSyms L em t (i + 1) ms]

theorem count_live_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  simp only [segSyms, List.count_cons, count_live_flagSyms]
  by_cases h : live = some (r, s) <;> simp [h]

theorem count_live_segsOf (c : Content) (a : ℕ) (sd : Fin 4) (em t : Option ℕ) (r : ℕ) :
    (segsOf c (some (a, sd)) em t r).count (Sym.SEG true) = if a = r then 1 else 0 := by
  simp only [segsOf, List.count_append, count_live_segSyms, Option.some.injEq, Prod.mk.injEq]
  by_cases h : a = r
  · subst h; fin_cases sd <;> simp
  · simp [h]

theorem count_live_recsFrom (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) : ∀ (k r : ℕ),
    (recsFrom c mk r k).count (Sym.SEG true) = if r ≤ a ∧ a < r + k then 1 else 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.count_append, List.count_cons, hlive,
        count_live_segsOf, count_live_recsFrom c mk a sd hlive k (r + 1)]
      by_cases h1 : a = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
        · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
        · have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
          first
            | (simp only [if_neg h2, if_neg h3]; simp [h1]; done)
            | (rw [if_neg h2, if_neg h3]; simp [h1]; done)
            | (simp [h1, h2, h3]; done)

theorem count_live_plain (l : List Sym) (h : ∀ x ∈ l, Plain x) : l.count (Sym.SEG true) = 0 :=
  List.count_eq_zero.mpr fun hx => by simpa [Plain] using h _ hx

/-- **Exactly one `LIVE`** in any laid-out word whose LIVE mark is on a real
record (ROUND3 D-l). -/
theorem render_count_live (c : Content) (mk : Marks) (a : ℕ) (sd : Fin 4)
    (hlive : mk.live = some (a, sd)) (ha1 : 1 ≤ a) (han : a ≤ c.n) :
    (render c mk).count (Sym.SEG true) = 1 := by
  simp only [render, List.count_append, List.count_cons,
    count_live_plain _ (plain_preSyms c mk), count_live_plain _ (plain_postSyms c),
    count_live_recsFrom c mk a sd hlive c.n 1]
  simp [show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.CarriedWordSelection
section

set_option autoImplicit false

namespace Tile.Construction.Select.CarriedWordSelection

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet markAt Binds)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Encoding.TileSetEncoder (Side4)

open Tile.Construction.Passes.Out.CarriedWord

/-- A segment's tiles bind across the opposite of the segment's own direction. -/
theorem segDir_eq (s : Fin 4) : segDir s = (side4 s).dir.opposite := by
  rw [segDir, side4_add_two, Tile.Construction.Encoding.TileSetEncoder.Side4.dir_opp]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The takeable flags are the Tile.Construction.Encoding.SideEncoder candidates.**  In segment
`s` of record `r`, the flag at ordinal `j` is takeable (`≠ n`) exactly when tile `j`
is in the binding set of the record's tile across that side. -/
theorem takeable_iff_mem_bindingSet (r : ℕ) (h : 1 ≤ r ∧ r ≤ code.tiles.length) (s : Fin 4)
    (j : Fin code.tiles.length) :
    (codeTab code hcode r s)[(j : ℕ)]'(by
        rw [codeTab_eq code hcode r h, List.length_ofFn]; exact j.isLt) ≠ Mark.n ↔
      tileAt code j ∈ bindingSet code hcode (recTile code r h) (segDir s) := by
  simp only [codeTab_eq code hcode r h, List.getElem_ofFn, ne_eq,
    Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff, not_not,
        Tile.Construction.Encoding.SideEncoder.mem_bindingSet,
    Tile.Construction.Encoding.SideEncoder.tileAt_mem_tileFinset, true_and]

end Tile.Construction.Select.CarriedWordSelection



end

-- source: Tile.Construction.Native.CommitLegal
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommitLegal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

namespace FirstDecode

variable {Cell Tile Side Target : Type*} [DecidableEq Cell]
  (L : CommitLayout Cell Tile Side Target)

/-- **The first-decode classifier.**  A placement of `τ` at the vacant cell `x` that
turns the §7 decode from `none` into `some t` is exactly one of: a seed-classified
centre; a side-gating centre with `P_k` and the entry holding afterwards; or, with an
old gating centre, a take at station `k`, a late pass at an earlier station while the
take was already there, or a late entry completion while `P_k` already held. -/
theorem firstDecode_cases {c : Configuration Cell Tile} {x : Cell} {τ : Tile} {t : Target}
    (hvac : c x = none) (h0 : L.decode c = none) (h1 : L.decode (c.place x τ) = some t) :
    (x = L.center ∧ L.seedOf τ = some t) ∨
    (x = L.center ∧ L.seedOf τ = none ∧ ∃ d k, L.sideOf τ = some d ∧
        L.Commit d k (c.place x τ) ∧ L.entry d k (c.place x τ) = some t) ∨
    (x ≠ L.center ∧ ∃ σ d k, c L.center = some σ ∧ L.seedOf σ = none ∧
        L.sideOf σ = some d ∧ L.Commit d k (c.place x τ) ∧
        L.entry d k (c.place x τ) = some t ∧
        ((x = L.station d k ∧ L.IsTake d k τ) ∨
         ((∃ ρ, c (L.station d k) = some ρ ∧ L.IsTake d k ρ) ∧
            ∃ j < k, x = L.station d j) ∨
         (L.Commit d k c ∧ L.entry d k c = none))) := by
  classical
  obtain ⟨τc, hτc, hbranch⟩ := (L.decode_eq_some_iff _ t).mp h1
  by_cases hx : x = L.center
  · subst hx
    rw [Configuration.place_same] at hτc
    cases Option.some.inj hτc
    rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
    · exact Or.inl ⟨rfl, hs⟩
    · exact Or.inr (Or.inl ⟨rfl, hs, d, k, hd, hk, he⟩)
  · refine Or.inr (Or.inr ⟨hx, ?_⟩)
    have hcen : c L.center = some τc := by
      rw [Configuration.place_of_ne _ _ (Ne.symm hx)] at hτc
      exact hτc
    rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
    · have := L.decode_seed hcen hs
      rw [h0] at this
      exact absurd this (by simp)
    refine ⟨τc, d, k, hcen, hs, hd, hk, he, ?_⟩
    by_cases hkc : L.Commit d k c
    · refine Or.inr (Or.inr ⟨hkc, ?_⟩)
      cases hec : L.entry d k c with
      | none => rfl
      | some t' =>
          have := L.decode_commit hcen hs hd hkc hec
          rw [h0] at this
          exact absurd this (by simp)
    · by_cases hT : x = L.station d k ∧ L.IsTake d k τ
      · exact Or.inl hT
      · right; left
        obtain ⟨hlt, ⟨ρ, hρ, htake⟩, hpass⟩ := hk
        have hsk : L.station d k ≠ x := by
          intro heq
          rw [heq, Configuration.place_same] at hρ
          cases Option.some.inj hρ
          exact hT ⟨heq.symm, htake⟩
        rw [Configuration.place_of_ne _ _ hsk] at hρ
        refine ⟨⟨ρ, hρ, htake⟩, ?_⟩
        by_contra hnone
        push Not at hnone
        apply hkc
        refine ⟨hlt, ⟨ρ, hρ, htake⟩, fun j hj => ?_⟩
        obtain ⟨σ, hσ, hp⟩ := hpass j hj
        rw [Configuration.place_of_ne _ _ (fun h => hnone j hj h.symm)] at hσ
        exact ⟨σ, hσ, hp⟩

end FirstDecode

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

end Generic

section Positional

variable {Cell Tile Side Target : Type*}

end Positional

end Tile.Construction.Native.CommitLegal

namespace Tile.Construction.Native.CommitLegal

end Tile.Construction.Native.CommitLegal



end

-- source: Tile.Construction.Select.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Select.Sites

open Tile.Geometry Tile.ATAM Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Race.Generated (pos)

theorem siteBit_strictMono (n w : ℕ) : StrictMono (siteBit n w) := by
  intro j k hjk
  unfold siteBit
  have h1 : j / n ≤ k / n := Nat.div_le_div_right hjk.le
  have h2 : j / (4 * n) ≤ k / (4 * n) := Nat.div_le_div_right hjk.le
  omega

theorem rotQ_injective : Function.Injective rotQ := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [rotQ, pos] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> omega

theorem rotQn_injective (j : ℕ) : Function.Injective (rotQn j) :=
  rotQ_injective.iterate _

/-- `blockOff` is injective on bounded cells. -/
theorem blockOff_injOn {n : ℕ} {p q : Position 3} (hp : Bounded n p) (hq : Bounded n q)
    (h : Tile.Construction.Model.Repr.blockOff n p = Tile.Construction.Model.Repr.blockOff n q) :
        p = q := by
  funext i
  have := congrArg (fun o : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale n) =>
    (((o i : Fin _) : ℕ) : ℤ)) h
  rw [blockOff_coe_of_bounded hp, blockOff_coe_of_bounded hq] at this
  omega

theorem commitNative_injOn (n : ℕ) {j k : ℕ} (hjk : j < k) :
    commitNative n j ≠ commitNative n k := by
  intro h
  have h0 := congrFun h 0
  have hs := siteBit_strictMono n (Tile.Construction.Model.Scale.widths n).1 hjk
  simp [commitNative, Tile.Construction.Model.Repr.selectCommitRel, pos] at h0
  omega

/-- Distinct in-range sites of one side are distinct cells. -/
theorem station_ne_station (n : ℕ) (d : Fin 4) {j k : ℕ} (hjk : j < k) (hk : k < siteCount n) :
    station n d j ≠ station n d k := by
  intro h
  exact commitNative_injOn n hjk (rotQn_injective d
    (blockOff_injOn (station_bounded n d j (by omega)) (station_bounded n d k hk) h))

variable {T : Type*} {code : CanonicalTargetCode 2}

/-- **P15 layout separation for the positional R5 layout, for every `n`.** -/
theorem layoutSeparated {SL : Type} [DecidableEq SL] (code : CanonicalTargetCode 2) (n : ℕ)
    (seedOf : TileType 3 (GluePort SL) → Option (TileType 2 (GluePort code.Label)))
    (sideOf : TileType 3 (GluePort SL) → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → TileType 3 (GluePort SL) → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ) :
    Tile.Construction.Native.CommitLegal.Separated (layout code n seedOf sideOf IsTake IsPass
        take_not_pass) :=
  ⟨fun d k hk => station_ne_center n d k hk,
   fun d _ _ hjk hk => station_ne_station n d hjk hk⟩

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites

end Tile.Construction.Select.Sites



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.SiteIndex
section

set_option autoImplicit false

namespace Tile.Construction.Select.SiteIndex

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem flagSyms_get (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark) (j : ℕ), (flagSyms L em t i ms)[j]? =
      ms[j]?.map fun m => Sym.flag m (L && decide (em = some (i + j)))
          (L && decide (t = some (i + j)))
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms, 0 => by simp [flagSyms]
  | i, m :: ms, j + 1 => by
      rw [flagSyms, List.getElem?_cons_succ, flagSyms_get L em t (i + 1) ms j,
        List.getElem?_cons_succ]
      simp only [show i + 1 + j = i + (j + 1) by omega]

/-- Bit `6j + q` of a row of six-bit symbols is bit `q` of symbol `j`. -/
theorem bits_get6 : ∀ (l : List Sym), (∀ x ∈ l, (encF x).length = 6) →
    ∀ (j q : ℕ), q < 6 → (bits l)[6 * j + q]? = l[j]?.bind fun x => (encF x)[q]?
  | [], _, j, q, _ => by simp
  | x :: l, h, 0, q, hq => by
      rw [bits_cons, List.getElem?_append_left (by rw [h x (by simp)]; omega)]
      simp
  | x :: l, h, j + 1, q, hq => by
      rw [bits_cons, List.getElem?_append_right (by rw [h x (by simp)]; omega), h x (by simp)]
      rw [show 6 * (j + 1) + q - 6 = 6 * j + q by omega,
        bits_get6 l (fun y hy => h y (by simp [hy])) j q hq]
      simp

theorem flagSyms_six (L : Bool) (em t : Option ℕ) (i : ℕ) (ms : List Mark) :
    ∀ x ∈ flagSyms L em t i ms, (encF x).length = 6 := by
  induction ms generalizing i with
  | nil => simp [flagSyms]
  | cons m ms ih =>
      intro x hx
      rw [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih (i + 1) x hx

theorem recsFrom_split (c : Content) (mk : Marks) :
    ∀ (k a l : ℕ), recsFrom c mk a (k + l) = recsFrom c mk a k ++ recsFrom c mk (a + k) l
  | 0, a, l => by simp [recsFrom]
  | k + 1, a, l => by
      rw [show k + 1 + l = (k + l) + 1 by omega, recsFrom, recsFrom_split c mk k (a + 1) l,
        recsFrom]
      simp [show a + 1 + k = a + (k + 1) by omega]

/-- The segments of a record before segment `s`, and the ones after. -/
theorem segsOf_split (c : Content) (hwf : c.WF) (live : Option (ℕ × Fin 4)) (em t : Option ℕ)
    (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ X Y, segsOf c live em t r = X ++ segSyms c live em t r s ++ Y ∧
      (bits X).length = s.val * (6 + 6 * c.n) := by
  have hl : ∀ s', (bits (segSyms c live em t r s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf r s' hr.1 hr.2]
  fin_cases s
  · exact ⟨[], segSyms c live em t r 1 ++ segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp⟩
  · exact ⟨segSyms c live em t r 0, segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [hl]⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1, segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1 ++ segSyms c live em t r 2, [],
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩

/-- The word around the flags of segment `s` of record `r`. -/
theorem render_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ A R, render c mk = A ++ flagSyms (decide (mk.live = some (r, s))) mk.em mk.t 0 (c.tab r s) ++
        R ∧
      (bits A).length = 126 + 180 * w + (r - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) := by
  obtain ⟨X, Y, hXY, hX⟩ := segsOf_split c hwf mk.live mk.em mk.t r hr s
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (r - 1) ++ (recSyms c mk r ++ recsFrom c mk (r + 1) (c.n - r)) := by
    have h1 := recsFrom_split c mk (r - 1) 1 (c.n - r + 1)
    rw [show r - 1 + (c.n - r + 1) = c.n by omega, show 1 + (r - 1) = r by omega] at h1
    rw [h1, recsFrom]
  refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
      recsFrom c mk 1 (r - 1) ++ [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))] ++
      X ++ [Sym.SEG (decide (mk.live = some (r, s)))],
    Y ++ recsFrom c mk (r + 1) (c.n - r) ++ postSyms c, ?_, ?_⟩
  · rw [render, hsplit, recSyms, hXY, segSyms]
    simp [List.append_assoc]
  · simp only [bits_append, List.length_append, hX,
      len_recsFrom c hwf mk (r - 1) 1 le_rfl (by omega), preSyms,
      len_cbSyms mk.sstar w 0 c.cb hw, hcb]
    simp [bits, encF, enc]
    ring

/-- **The site formula on the word.**  Bit `siteBit n w k` of the station row is the T mark
of flag site `k = 4n(r-1) + ns + j`. -/
theorem written_site (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4)
    (j : ℕ) (hj : j < c.n) :
    (true :: bits (render c mk))[Tile.Construction.Select.Sites.siteBit c.n w
        (4 * c.n * (r - 1) + c.n * s.val + j)]? =
      some (decide (mk.live = some (r, s)) && decide (mk.t = some j)) := by
  obtain ⟨A, R, hAR, hA⟩ := render_split c hwf w hcb hw mk r hr s
  have hn : 0 < c.n := by omega
  have hs := s.isLt
  have hk1 : (4 * c.n * (r - 1) + c.n * s.val + j) / c.n = 4 * (r - 1) + s.val := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = j + c.n * (4 * (r - 1) + s.val) by ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have hk2 : (4 * c.n * (r - 1) + c.n * s.val + j) / (4 * c.n) = r - 1 := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = (c.n * s.val + j) + 4 * c.n * (r - 1) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
  have hpos : Tile.Construction.Select.Sites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s.val + j) =
      (bits A).length + (6 * j + 4) + 1 := by
    unfold Tile.Construction.Select.Sites.siteBit
    rw [hk1, hk2, hA]
    ring
  rw [hpos, List.getElem?_cons_succ, hAR, bits_append, bits_append,
    List.getElem?_append_left (by
      rw [List.length_append, len_flagSyms, hwf r s hr.1 hr.2]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    bits_get6 _ (flagSyms_six _ _ _ _ _) j 4 (by norm_num), flagSyms_get]
  have hjl : j < (c.tab r s).length := by rw [hwf r s hr.1 hr.2]; exact hj
  rw [List.getElem?_eq_getElem hjl]
  simp [encF, enc]

end Tile.Construction.Select.SiteIndex



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Select.Origin
section

set_option autoImplicit false

namespace Tile.Construction.Select.Origin

open Tile.Geometry Tile.ATAM Tile.Simulation

open Tile.Construction.Select.Sites (rotQn commitNative station siteBit)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow rho comp)

variable {L : Type} [DecidableEq L]

/-- **`Tile.Construction.Select.Sites.rotQn` is `QT.rhoPow`.** Both iterate the same quarter turn
`QT.rho = rotQ` the same number of times, so they agree exactly, for every side
`d : Fin 4` — no `4 - d` correction. -/
theorem rotQn_eq_rotatePosition (d : Fin 4) (p : Position 3) :
    rotQn (d : ℕ) p = (rhoPow (d : ℕ)).rotatePosition p := by
  fin_cases d <;> funext i <;> fin_cases i <;>
    simp [rotQn, Tile.Construction.Select.Sites.rotQ, rhoPow, rho, comp, QuarterTurn.rotatePosition,
      Tile.Construction.Race.Generated.pos]

end Tile.Construction.Select.Origin

namespace Tile.Construction.Select.Origin

end Tile.Construction.Select.Origin



end

-- source: Tile.Construction.Select.PubSound
section

set_option autoImplicit false

namespace Tile.Construction.Select.PubSound

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

/-- **The R5 side step is the `Side4` direction step**, for every side. -/
theorem sideStep_eq_side4 (s : Side) :
    sideStep s = (Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step := by
  fin_cases s <;> funext k <;> fin_cases k <;> rfl

end Tile.Construction.Select.PubSound



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

/-- **The seed word encodes its `LIVE` mark** (A7's `Encodes`, width `(widths n).1`). -/
theorem seedWord_encodes (n r : ℕ) (d : Fin 4) (hr : 1 ≤ r ∧ r ≤ code.tiles.length) :
    Encodes code hcode (Tile.Construction.Model.Scale.widths n).1 (seedWord code hcode n r d) r
        d := by
  refine ⟨hr, (false, false), seedCB n, seedProbe n, seed_framed code hcode n, ?_, rfl⟩
  intro x hx
  simp only [seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Seed.CodeBuilderSeedInput
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedInput

open Tile.Geometry Tile.Simulation

namespace Input

variable {code : CanonicalTargetCode 2}

/-- Validity of the target code bounds the extracted identifier. -/
theorem tileId_lt (input : Input code) (hcode : code.Valid) :
    input.tileId < code.tiles.length := by
  apply hcode.tileId_lt input.entry
  rw [input.seed_eq]
  exact List.mem_cons_self

end Input

end Tile.Construction.Seed.CodeBuilderSeedInput



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

theorem encF_length_ne_five (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : (encF s).length ≠
    5 := by
  cases s <;> simp [encF,enc]

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

theorem SemanticTakePrefix.last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    events.getLast? = some true → SemanticTakePrefix q word input out events := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    intro hl
    obtain ⟨rfl,ht⟩ := (expectedEvents_last_true _ _ _ k).mp hl
    exact .here q s rest a s' q' hk step ht
  | next q s rest a s' q' input out events step tail ih =>
    intro hl
    cases he : events.getLast? with
    | none =>
      have hnil : events = [] := List.getLast?_eq_none_iff.mp he
      subst events
      simp only [List.append_nil] at hl
      exact False.elim (encF_length_ne_five s ((expectedEvents_last_true _ _ _ _).mp hl).1)
    | some b =>
      have hb : b = true := by
          simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false]
                                at hl <;> cases hl

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,
        iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb
          probe p s ∧
      HselSemanticPrefix
        (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
            (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)) ++
      [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    (evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin
        input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? =
        some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hl
  · intro hn
    have hrow : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
        r.s [r.b] [r.bp] [namedTakeB r.s r.b r.bp r.t] r.t :=
      .cons r.s r.b [] [] [] r.t r hr rfl rfl hk (.nil r.t)
    have hfull := hpath.append hrow
    have ht : v.take st ++ [r.b] = v.take (st+1) := by
      rw [List.take_add_one,hbit,Option.toList_some]
    have hpre : v.take st ++ [r.b] <+: v := by
      rw [ht]
      exact ⟨v.drop (st+1),List.take_append_drop _ _⟩
    obtain ⟨dig,cb,probe,hfr,hw,hv,hsem⟩ := encodes_prefix_effect code hcode d W v p s hEnc
      _ _ _ r.t hpre hfull
    refine ⟨dig,cb,probe,hfr,hw,hv,hsel_take_of_last hsem ?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,hn]

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

theorem entry_eq (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
        (PhysicalTile 3 String)) :
    (layout code hcode hseed scalePred decoder).entry d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
  simp only [layout_eq_positional, Tile.Construction.Native.CommitLegal.positionalLayout]

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Select.Take
section

set_option autoImplicit false

namespace Tile.Construction.Select.Take

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark TargetTile tileAt bindingSet)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_cbSyms len_recsFrom recsFrom_split len_segSyms)

/-- A semantic TAKE prefix of `l₁ ++ l₂` is one of `l₁`, or follows a legal run of all
of `l₁`, consuming its bits first. -/
theorem stp_append : ∀ (l₁ l₂ : List Sym) (q : SState) (i o e : List Bool),
    SemanticTakePrefix q (l₁ ++ l₂) i o e →
    SemanticTakePrefix q l₁ i o e ∨
      ∃ (q' : SState) (i' o' e' : List Bool), Run q l₁ q' ∧
        SemanticTakePrefix q' l₂ i' o' e' ∧ i = bits l₁ ++ i'
  | [], _, q, i, o, e, h => Or.inr ⟨q, i, o, e, .nil q, h, rfl⟩
  | x :: l₁, l₂, q, i, o, e, h => by
      rw [List.cons_append] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          exact Or.inl (.here q x l₁ a s' q' hk step take)
      | next _ _ _ a s' q' input out events step tail =>
          rcases stp_append l₁ l₂ q' input out events tail with h1 |
              ⟨q'', i', o', e', hrun, h2, hi⟩
          · exact Or.inl (.next q x l₁ a s' q' input out events step h1)
          · refine Or.inr ⟨q'', i', o', e', .cons q x l₁ a s' q' q'' step hrun, h2, ?_⟩
            rw [hi, bits_cons, List.append_assoc]

theorem semanticTake_dead {q : SState} (hq : q.live = false) (x : Sym) (a : Act) :
    semanticTake (sig q) x a = false := by
  simp [semanticTake, sig, hq]

theorem semanticTake_nonflag (g : Bool × Bool × Bool × Bool) (x : Sym)
    (hx : ∀ m e t, x ≠ Sym.flag m e t) (a : Act) : semanticTake g x a = false := by
  cases x with
  | flag m e t => exact absurd rfl (hx m e t)
  | _ => simp [semanticTake]

/-- A dead SELECT stays dead on every symbol other than `SEG true`. -/
theorem step_dead {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hq : q.live = false) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | flag m e t =>
      simp only [selectStep, hq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- **No TAKE while SELECT is dead**, on a list without `SEG true`. -/
theorem no_take_dead : ∀ (l : List Sym) (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → q.live = false → ¬ SemanticTakePrefix q l i o e
  | [], _, _, _, _, _, _, h => by cases h
  | x :: l, q, i, o, e, hl, hq, h => by
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_dead hq] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_dead hq (hl x List.mem_cons_self) step) tail

theorem killer_nonflag {x : Sym} (hx : Killer x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem inert_nonflag {x : Sym} (hx : Inert x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem step_killer {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hk : Killer x) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | _ => exact hk.elim

/-- **No TAKE on a guarded list without `SEG true`**, from any SELECT state. -/
theorem no_take_guarded : ∀ (l : List Sym), Guarded l → ∀ (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → ¬ SemanticTakePrefix q l i o e := by
  intro l hg
  induction hg with
  | nil => intro q i o e _ h; cases h
  | kill x l hx =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (killer_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_killer hx (hl x List.mem_cons_self) step) tail
  | skip x l hx _ ih =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (inert_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact ih q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy)) tail

/-- **A TAKE inside a flag list** is at a `y` or `f` flag of list index `j`, after
`6j + 5` bits. -/
theorem stp_flags : ∀ (ms : List Mark) (i : ℕ) (q : SState) (inp o e : List Bool),
    SemanticTakePrefix q (flagSyms true none none i ms) inp o e →
    ∃ j, j < ms.length ∧ inp.length = 6 * j + 5 ∧
      (ms[j]? = some Mark.y ∨ ms[j]? = some Mark.f)
  | [], _, _, _, _, _, h => by simp only [flagSyms] at h; cases h
  | m :: ms, i, q, inp, o, e, h => by
      simp only [flagSyms] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          obtain ⟨-, -, -, m', em, t, hflag, hm⟩ :=
            (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
          simp only [Sym.flag.injEq] at hflag
          refine ⟨0, by simp, ?_, ?_⟩
          · simp [encF, enc]
          · rw [hflag.1]; simpa using hm
      | next _ _ _ a s' q' input out events step tail =>
          obtain ⟨j, hj, hlen, hm⟩ := stp_flags ms (i + 1) q' input out events tail
          refine ⟨j + 1, by simp; omega, ?_, by simpa using hm⟩
          rw [List.length_append, hlen]
          simp [encF, enc]
          omega

theorem guarded_postSyms (c : Content) : Guarded (postSyms c) := by
  unfold postSyms
  refine .skip _ _ trivial ?_
  induction c.probe with
  | nil => exact .skip _ _ trivial (.skip _ _ trivial .nil)
  | cons b l ih => exact .skip _ _ trivial ih

/-- The LIVE segment of a rendered word, with the bit length of everything before its
`SEG` and a guarded remainder. -/
theorem render_live_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) :
    ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
      (bits A).length + 6 =
        126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
      Guarded R := by
  have hl : ∀ s', (bits (segSyms c mk.live mk.em mk.t p s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf p s' hp.1 hp.2]
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p)) := by
    have h1 := recsFrom_split c mk (p - 1) 1 (c.n - p + 1)
    rw [show p - 1 + (c.n - p + 1) = c.n by omega, show 1 + (p - 1) = p by omega] at h1
    rw [h1, recsFrom]
  have hseg : segSyms c mk.live mk.em mk.t p s =
      Sym.SEG true :: flagSyms true mk.em mk.t 0 (c.tab p s) := by
    simp [segSyms, hlive]
  have hrest : Guarded (recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) := by
    cases hk : c.n - p with
    | zero => simpa [recsFrom] using guarded_postSyms c
    | succ k => simp only [recsFrom, recSyms, List.cons_append, List.append_assoc]; exact .kill _ _
                    trivial
  have key : ∀ X Y : List Sym,
      segsOf c mk.live mk.em mk.t p = X ++ segSyms c mk.live mk.em mk.t p s ++ Y →
      (bits X).length = s.val * (6 + 6 * c.n) →
      Guarded (Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) →
      ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
        (bits A).length + 6 =
          126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
        Guarded R := by
    intro X Y hXY hX hY
    refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
        recsFrom c mk 1 (p - 1) ++ [Sym.B (decide (mk.bstar = some p))
            (decide (mk.bdag = some p))] ++
        X, Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c, ?_, ?_, hY⟩
    · rw [render, hsplit, recSyms, hXY, hseg]
      simp [List.append_assoc]
    · simp only [bits_append, List.length_append, hX,
        len_recsFrom c hwf mk (p - 1) 1 le_rfl (by omega), preSyms,
        len_cbSyms mk.sstar w 0 c.cb hw, hcb]
      simp [bits, encF, enc]
      ring
  fin_cases s
  · refine key [] (segSyms c mk.live mk.em mk.t p 1 ++ segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0) (segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp [hl]) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1)
      (segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1 ++
      segSyms c mk.live mk.em mk.t p 2) [] (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simpa using hrest

/-- **A semantic TAKE on a rendered word with LIVE `(p, s)`** is at a `y`/`f` flag of
ordinal `j` of segment `(p, s)`, after exactly the bits before that flag plus five. -/
theorem render_take (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) (hem : mk.em = none) (ht : mk.t = none)
    (inp o e : List Bool)
    (h : SemanticTakePrefix Tile.Construction.Select.Select.Data.q0 (render c mk) inp o e) :
    ∃ j, j < c.n ∧
      inp.length = 126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) +
        6 * j + 5 ∧
      ((c.tab p s)[j]? = some Mark.y ∨ (c.tab p s)[j]? = some Mark.f) := by
  obtain ⟨A, R, hAR, hA, hR⟩ := render_live_split c hwf w hcb hw mk p hp s hlive
  have hcount := render_count_live c mk p s hlive hp.1 hp.2
  rw [hAR] at h hcount
  rw [hem, ht] at h
  simp only [List.count_append, List.count_cons, count_live_flagSyms, beq_self_eq_true,
    if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  have hR0 : ∀ x ∈ R, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  rcases stp_append A _ _ inp o e h with h1 | ⟨q', i', o', e', hrun, h2, hi⟩
  · exact absurd h1 (no_take_dead A _ inp o e hA0 rfl)
  · cases h2 with
    | here _ _ _ a s' q'' hk step take =>
        rw [semanticTake_nonflag _ _ (fun m e t h => by cases h)] at take
        exact absurd take (by simp)
    | next _ _ _ a s' q'' input out events step tail =>
        rcases stp_append _ R q'' input out events tail with h3 | ⟨q₃, i₃, o₃, e₃, -, h4, -⟩
        · obtain ⟨j, hj, hlen, hm⟩ := stp_flags (c.tab p s) 0 q'' input out events h3
          refine ⟨j, by rw [hwf p s hp.1 hp.2] at hj; exact hj, ?_, hm⟩
          rw [hi, List.length_append, List.length_append, hlen]
          have h6 : (encF (Sym.SEG true)).length = 6 := rfl
          rw [h6]
          omega
        · exact absurd h4 (no_take_guarded R hR q₃ i₃ o₃ e₃ hR0)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The canonical-row TAKE site and candidate.**  A semantic TAKE prefix of the SELECT
row of a framed code content with LIVE `(p, s)` ends at the station bit `siteBit n W k`
of an in-range site `k`, whose positional candidate is a tile of the binding set of the
record's tile across `segDir s`. -/
theorem take_candidate (W : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent
        code hcode dig cb probe))
    (hw : ∀ x ∈ cb, x.length = W) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (d : Fin 4) (input out events : List Bool)
    (h : HselTakePrefix (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode
        dig cb probe)
      (selInMarks (p, s))) input out events) :
    ∃ k, k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      input.length = Tile.Construction.Select.Sites.siteBit code.tiles.length W k + 1 ∧
      ∃ t, Tile.Construction.Select.Sites.cand code code.tiles.length d k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) := by
  set c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with hc
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  cases h with
  | header input' out' events' tail =>
      rw [← render_eq_rowF] at tail
      obtain ⟨j, hj, hlen, hm⟩ := render_take c hwf W hfr.1 hw (selInMarks (p, s)) p
        (by rw [hn]; exact hp) s rfl rfl rfl input' out' events' tail
      rw [hn] at hj hlen
      have hpos : 0 < code.tiles.length := by omega
      set k := 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j with hk
      have hk1 : k / code.tiles.length = 4 * (p - 1) + s.val := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
      have hk2 : k / (4 * code.tiles.length) = p - 1 := by
        have hs := s.isLt
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            (code.tiles.length * s.val + j) + 4 * code.tiles.length * (p - 1) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
      have hk3 : k % code.tiles.length = j := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      have hkc : k < Tile.Construction.Select.Sites.siteCount code.tiles.length := by
        unfold Tile.Construction.Select.Sites.siteCount
        have hs := s.isLt
        have hp1 : p - 1 + 1 ≤ code.tiles.length := by omega
        rw [hk]
        nlinarith
      refine ⟨k, hkc, ?_, tileAt code ⟨j, hj⟩, ?_, ?_⟩
      · rw [List.length_cons, hlen]
        unfold Tile.Construction.Select.Sites.siteBit
        rw [hk1, hk2]
        ring
      · unfold Tile.Construction.Select.Sites.cand
        rw [if_pos hkc, hk3, List.getElem?_eq_getElem hj]
        rfl
      · rw [← Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet code hcode p
          hp s ⟨j, hj⟩]
        have hm' : (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode p s)[j]? =
            some Mark.y ∨
            (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode p s)[j]? =
                some Mark.f := hm
        have hlt : j < (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode p
            s).length := by
          rw [Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s,
              List.length_ofFn]; exact hj
        rw [List.getElem?_eq_getElem hlt] at hm'
        rcases hm' with hy | hf
        · rw [Option.some.inj hy]; exact fun h => by cases h
        · rw [Option.some.inj hf]; exact fun h => by cases h

/-- **The same for every canonical current TAKE of a word encoding the row.** -/
theorem encodes_take_candidate (W : ℕ) (v : List Bool) (p : ℕ) (s : Fin 4) (d : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
        (input out events : List Bool)
    (htake : CanonicalTakePrefix code hcode W v p s input out events) :
    ∃ k, k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      input.length = Tile.Construction.Select.Sites.siteBit code.tiles.length W k + 1 ∧
      ∃ t, Tile.Construction.Select.Sites.cand code code.tiles.length d k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
            hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) := by
  obtain ⟨dig, cb, probe, hfr, hw, -, ht⟩ := htake
  exact take_candidate code hcode W dig cb probe hfr hw p hEnc.1 s d input out events ht

end Tile.Construction.Select.Take



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

/-- The fixed certificate's all-stock clause is the existing PNI predicate
on S*, with the exact same carrier and whole-fibre predecessor relation. -/
theorem Valid.identified {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourIdentified (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) (@Prev certificate) := by
  intro role neighbour direction hstock hpositive
  have hstock' : neighbour ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    rw [← Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []]
    exact hstock
  rw [Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []] at hpositive
  exact valid.contact role neighbour direction hstock' hpositive

/-- Forget matching while preserving the fixed all-role orientation. -/
theorem Valid.oriented {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourOriented (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) := by
  intro role neighbour direction hstock hpositive
  rcases valid.identified code hcode hseed role neighbour direction hstock hpositive with
    ⟨hpred,_⟩ | hchild
  · exact Or.inl hpred
  · exact Or.inr hchild

/-- The initial base is occupancy, for every alias, including the actual
seed root. This theorem does not assert initially matching glues. -/
theorem Valid.seed_closed {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate)
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState.val := by
  rw [seedState_raw]
  intro position role hvalue
  have occupied : InitiallyOccupied certificate code hcode hseed position role := by
    by_cases hroot : position = initialRoot code hseed
    · exact valid.root_base code hcode htemp hseed position role hroot hvalue
    · exact valid.other_base code hcode htemp hseed position role hroot hvalue
  obtain ⟨neighbour,hneighbour⟩ := occupied
  change (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) ≠ none
  rw [hneighbour]
  exact Option.some_ne_none neighbour

/-- Every finite prefix has the weak occupied-predecessor invariant. -/
theorem Valid.finite_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0
        []).FiniteProduces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.PredecessorClosed.finiteProduces _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

/-- The existing finite/omega production API supplies the same weak
invariant without a new scheduler or an omega concatenation. -/
theorem Valid.produces_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).Produces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.predecessorClosed_of_producible _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Every direction is one of the six enumerated faces. -/
theorem direction_surj (e : Direction 3) : ∃ k : Fin 6, Tile.Construction.Family.Seed.direction k =
    e := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- A stock tile with one glued face is in the certificate domain. -/
theorem mem_nonblankStock (t : TileType 3 (GluePort String))
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
        (e : Direction 3) (l : String)
    (he : t e = some l) : t ∈ nonblankStock := by
  unfold nonblankStock
  refine Finset.mem_filter.mpr ⟨ht, ?_⟩
  obtain ⟨k, hk⟩ := direction_surj e
  unfold nonblank
  refine List.any_eq_true.mpr ⟨k, List.mem_finRange k, ?_⟩
  rw [hk, he]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **The chosen raw parent is present in the finite past of the child.** -/
theorem past_parent_present (raw : RawSkeleton history) (child : history.NonseedOccurrence)
    (past : history.FinitePast child) :
    past.state.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hbound := (raw.parent child).atom.bound
  have hearlier := (raw.parent child).atom.earlier
  generalize (raw.parent child).atom.ref = ref at hbound hearlier
  generalize (raw.parent child).atom.position = position at hbound ⊢
  generalize (raw.parent child).atom.tile = tile at hbound ⊢
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank child at hearlier
    cases history with
    | finite placements run =>
      change Fin placements.length at child
      change placements[n]?.map (fun pl => (pl.position, pl.tile)) = some (position, tile)
        at hbound
      change n < child.val at hearlier
      obtain ⟨pl, hpl, hpt⟩ := Option.map_eq_some_iff.mp hbound
      have h' : (placements.take child.val)[n]? = some pl := by
        rw [List.getElem?_take_of_lt hearlier]; exact hpl
      have hmem : pl ∈ placements.take child.val := List.mem_of_getElem? h'
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      simp only [Prod.mk.injEq] at hpt
      rw [← hpt.1, ← hpt.2]
      exact this
    | omega source trace finish_eq =>
      change Nat at child
      change some ((trace.placement n).position, (trace.placement n).tile) = some (position, tile)
        at hbound
      change n < child at hearlier
      simp only [Option.some.injEq, Prod.mk.injEq] at hbound
      have hmem : trace.placement n ∈ trace.prefixPlacements child := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨n, hearlier⟩, rfl⟩
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      rw [← hbound.1, ← hbound.2]
      exact this

variable (htemp : code.temperature = 1)

include htemp

/-- **The raw parent lies across the predecessor face of every certificate role of the
child's tile.** -/
theorem parent_direction {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (child : history.NonseedOccurrence) (r : Role certificate)
    (hr : tileOf r = (history.placement child).tile) :
    (raw.parent child).direction = pred r := by
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have closed := valid.finite_occupied code hcode htemp hseed
    (past.run.toFiniteProduces (simulator code hcode hseed))
  have hval := past_parent_present raw child past
  have hstock : (raw.parent child).atom.tile ∈ (simulator code hcode hseed).tileSet :=
    past.state.property.1 _ _ hval
  have hpos : 0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
      (tileOf r) (raw.parent child).atom.tile (raw.parent child).direction := by
    rw [hr]; exact (raw.parent child).positive
  rcases valid.identified code hcode hseed r _ _ hstock hpos with
    ⟨hpred, _⟩ | ⟨c', htile, hchild⟩
  · exact hpred
  · exfalso
    have hvalue : past.state.1 (raw.parent child).atom.position = some (tileOf c') := by
      rw [← htile]; exact hval
    have hback := closed _ c' hvalue
    have hadj : (raw.parent child).atom.position =
        nbr (history.placement child).position (raw.parent child).direction :=
      (raw.parent child).adjacent.symm
    change past.state.1 (nbr (raw.parent child).atom.position (pred c')) ≠ none at hback
    rw [← hchild, hadj, nbr_nbr_opposite] at hback
    exact hback (past_canAttach child past).2.1

/-- **A present occurrence has its raw parent present**, in every predecessor-closed
substate of the final assembly. -/
theorem parent_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (child : history.NonseedOccurrence)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hstock := history.placement_mem child
  obtain ⟨l, hl, -, -⟩ := (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue
      ((history.placement child).tile (raw.parent child).direction)
      ((raw.parent child).atom.tile (raw.parent child).direction.opposite)).mp (by
    have h := (raw.parent child).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at h
    exact h)
  have hmem := mem_nonblankStock _ hstock _ l hl
  obtain ⟨δ, hδ⟩ := valid.coverage ⟨_, hmem⟩
  let r : Role certificate := ⟨⟨_, hmem⟩, ⟨δ, hδ⟩⟩
  have hdir := parent_direction htemp valid raw child r rfl
  have h := hclosed _ r hchild
  change st.1 (nbr (history.placement child).position (pred r)) ≠ none at h
  rw [← hdir] at h
  have hadj : nbr (history.placement child).position (raw.parent child).direction =
      (raw.parent child).atom.position := (raw.parent child).adjacent
  rw [hadj] at h
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have hfin := past_sub child past _ _ (past_parent_present raw child past)
  cases hst : st.1 (raw.parent child).atom.position with
  | none => exact absurd hst h
  | some t =>
    have := hsub _ _ hst
    rw [hfin] at this
    rw [Option.some.inj this]

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

/-- **Every raw ancestor of a present occurrence is present**, in every
predecessor-closed substate of the final assembly. -/
theorem ancestor_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile := by
  induction hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hchild
  | head hpc _ ih =>
    have h := parent_present htemp valid raw st hclosed hsub _ ih
    obtain ⟨hp, ht⟩ := parentOf_node raw hpc
    rw [hp, ht] at h
    exact h

/-- **In every producible substate of the final assembly**, e.g. the BEFORE state of a
one-step event into it, every raw ancestor of a present occurrence is present. -/
theorem ancestor_present_producible {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile :=
  ancestor_present htemp valid raw st (valid.produces_occupied code hcode htemp hseed hst) hsub
    hanc hchild

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Invariant.ReceiverInput
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ReceiverInput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece RunContext RunKind WordVersion NativeFrame Engine HandoffTarget)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- **A handoff into a TDN pass** comes from a TDN route (bits unchanged) or from a
TRAVEL route whose key's receiver is TDN (bits are the TRAVEL output). -/
theorem handoff_tdn {piece : SourcePiece} {frame : NativeFrame} {ctx : RunContext}
    {frame' : NativeFrame} (h : piece.handoff frame = some (.outgoing ctx frame'))
    {j : Fin 12} {p : Bool} (hk : ctx.kind = .tdn j p) :
    (∃ (w : WordVersion) (pass : Fin 12) (q : Bool),
        piece = .tdnRoute w pass q ∧ ctx.word.bits = w.bits) ∨
    (∃ (w : WordVersion) (par : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
        (key : Tile.Construction.Travel.TrvKey.Key)
        (live : Tile.Construction.Travel.TrvControl.finalKey
          (Engine.finalState (.travel mode) w.bits) = some (.live key)),
        piece = .travelRoute w par mode key live ∧
        (∃ pass, Tile.Construction.Travel.TrvKey.receiver key = .tdn pass) ∧
        ctx.word.bits = Engine.output (.travel mode) w.bits) := by
  cases piece with
  | tdnRoute w pass q =>
      left
      refine ⟨w, pass, q, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output, tdn_output]
      · simp at h
  | travelRoute w par mode key live =>
      right
      refine ⟨w, par, mode, key, live, rfl, ?_⟩
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · rename_i pass hrec
        simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        refine ⟨⟨pass, hrec⟩, ?_⟩
        rw [← h.1]
        simp only [WordVersion.write, SourcePiece.output]
  | bterm w side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | lift1 w par key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | copy w par pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk
      simp at hk
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp at h
  | tdmRoute w pass mode q =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        rw [← h.1] at hk
        simp at hk
  | _ => simp [SourcePiece.handoff] at h

/-- A source piece of TDN kind is a TDN station or a TDN route. -/
theorem tdn_piece {piece : SourcePiece} {j : Fin 12} {p : Bool}
    (hk : piece.context.kind = .tdn j p) :
    (∃ (w : WordVersion) (c : Fin w.bits.length), piece = .tdnStation w j p c) ∨
    (∃ w : WordVersion, piece = .tdnRoute w j p) := by
  cases piece <;> simp [SourcePiece.context] at hk
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inl ⟨_, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hk
    exact Or.inr ⟨_, rfl⟩

/-- A serial predecessor's PRE-choice refinement exists only between OUT stations. -/
theorem not_pending_tdn {parent child : Occurrence} {j : Fin 12} {p : Bool}
    (hk : child.source.context.kind = .tdn j p) :
    ¬ Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement parent child := by
  intro hpend
  unfold Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement at hpend
  rcases tdn_piece hk with ⟨w, c, hc⟩ | ⟨w, hc⟩ <;>
    · rw [hc] at hpend
      cases hb : parent.source <;> simp only [hb] at hpend

/-- A FAN-to-OUT join enters an OUT station, never a TDN pass. -/
theorem not_dispatch_tdn
    {parent : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    {child : Occurrence} {j : Fin 12} {p : Bool}
    (hk : child.source.context.kind = .tdn j p) :
    ¬ Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin parent child := by
  intro hjoin
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin at hjoin
  split at hjoin
  · rcases tdn_piece hk with ⟨w, c, hc⟩ | ⟨w, hc⟩ <;> simp_all
  · exact hjoin

/-- Within a TDN pass, every nonserial join keeps the same word and pass. -/
theorem pieceJoin_tdn {before after : SourcePiece}
    (hjoin : Tile.Construction.Passes.Out.OutgoingSource.PieceJoin before after)
    {j : Fin 12} {p : Bool} (hk : after.context.kind = .tdn j p) :
    before.context.kind = .tdn j p ∧ before.context.word = after.context.word := by
  cases hjoin <;> simp_all [SourcePiece.context]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The authenticated parent of a nonseed occurrence is strictly earlier. -/
theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem travelOrigin_mono (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence} {bits : List Bool}
    (hlt : history.rank parent < history.rank child) (h : TravelOrigin ancestry parent bits) :
    TravelOrigin ancestry child bits := by
  obtain ⟨origin, tr, w, par, mode, key, live, hr, rest⟩ := h
  exact ⟨origin, tr, w, par, mode, key, live, lt_trans hr hlt, rest⟩

/-- **Every registered TDN occurrence carries an actual earlier TRAVEL output.** -/
theorem tdn_from_travel (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (r : Occurrence) (j : Fin 12) (p : Bool),
      (ancestry.registration child).source = .outgoing r →
      r.source.context.kind = .tdn j p →
      TravelOrigin ancestry child r.source.context.word.bits := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro r j p hsrc hk
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | dispatchOutgoing before after edge =>
        exact absurd edge.graph (not_dispatch_tdn hk)
    | outgoing before after edge =>
        rw [← hn] at ih
        cases edge.graph with
        | serial hsource _ _ _ =>
            rw [← hsource] at hk ⊢
            exact travelOrigin_mono ancestry hlt
              (ih _ hlt parent rfl before j p hps hk)
        | pending _ _ refine _ =>
            exact absurd refine (not_pending_tdn hk)
        | join hjoin _ _ _ _ =>
            obtain ⟨hk', hword⟩ := pieceJoin_tdn hjoin hk
            rw [← hword]
            exact travelOrigin_mono ancestry hlt
              (ih _ hlt parent rfl before j p hps hk')
        | handoff target _ _ _ =>
            rcases handoff_tdn target hk with ⟨w, pass, q, hb, hbits⟩ |
                ⟨w, par, mode, key, live, hb, hrec, hbits⟩
            · have hk' : before.source.context.kind = .tdn pass q := by
                rw [hb]; rfl
              have hw : before.source.context.word.bits = w.bits := by
                rw [hb]; rfl
              rw [hbits, ← hw]
              exact travelOrigin_mono ancestry hlt
                (ih _ hlt parent rfl before pass q hps hk')
            · exact ⟨parent, before, w, par, mode, key, live, hlt, hps, hb, hrec, hbits⟩

/-- **The actual input of a registered receiver.**  Its original word is the literal
word of an exposed native seed anchor, or the output of an actual strictly earlier
registered TRAVEL route occurrence that hands off to the TDN chain ending at this
receiver's Q6 HEAD. -/
theorem receiver_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (context : ReceiverContext code)
      (role : ReceiverRole hcode hseed context),
      (ancestry.registration child).source = .receiver context role →
      SeedAnchored (hcode := hcode) (hseed := hseed) context ∨
      TravelOrigin ancestry child context.original.bits := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro context role hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    cases role with
    | q6 column index =>
        obtain ⟨anchor, hword, hrecv, hside, -⟩ := hinit
        exact Or.inl ⟨anchor, hword, hrecv, hside⟩
    | _ => simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiver _ before _ _ =>
        rw [← hn] at ih
        rcases ih _ hlt parent rfl context before hps with hseedw | horigin
        · exact Or.inl hseedw
        · exact Or.inr (travelOrigin_mono ancestry hlt horigin)
    | outgoingReceiver before _ _ _ target _ _ _ _ =>
        right
        obtain ⟨w, pass, q, hb, hbits⟩ := handoff_q6 target
        have hk : before.source.context.kind = .tdn pass q := by
          rw [hb]; rfl
        have hw : before.source.context.word.bits = w.bits := by
          rw [hb]; rfl
        rw [hbits, ← hw]
        exact travelOrigin_mono ancestry hlt
          (tdn_from_travel ancestry parent before pass q hps hk)

end

end Tile.Construction.Invariant.ReceiverInput



end

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

end

end Tile.Construction.Select.Input



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **A nonseed tile of the final assembly is an occurrence of the history.** -/
theorem exists_occurrence {p : Position 3} {t : TileType 3 (GluePort String)}
    (hfinal : finish.1 p = some t) (hseedp : (simulator code hcode hseed).seed p = none) :
    ∃ o : history.NonseedOccurrence,
      (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement (simulator code hcode hseed) hfinal with
      hstart | ⟨pl, hmem, hpos, htile⟩
    · change (simulator code hcode hseed).seed p = some t at hstart
      rw [hseedp] at hstart; exact absurd hstart (by simp)
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨(⟨i, hi⟩ : Fin placements.length), ?_, ?_⟩
      · change (placements.get ⟨i, hi⟩).position = p
        rw [List.get_eq_getElem, hget, hpos]
      · change (placements.get ⟨i, hi⟩).tile = t
        rw [List.get_eq_getElem, hget, htile]
  | omega source trace finish_eq =>
    rw [← finish_eq] at hfinal
    rw [System.OmegaSequence.limitState_val] at hfinal
    obtain ⟨n, hn⟩ := (source.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp hfinal
    rcases (trace.prefixRun n).start_value_or_exists_placement (simulator code hcode hseed) hn
      with hstart | ⟨pl, hmem, hpos, htile⟩
    · change (simulator code hcode hseed).seed p = some t at hstart
      rw [hseedp] at hstart; exact absurd hstart (by simp)
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
      refine ⟨(i.1 : Nat), ?_, ?_⟩
      · change (trace.placement i.1).position = p
        rw [hi, hpos]
      · change (trace.placement i.1).tile = t
        rw [hi, htile]

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

/-- **Every earlier slot of the same column is an ancestor station.** -/
theorem station_slot_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases hstep with ⟨hslot, hcol⟩ | ⟨hslot, -, -⟩
        · obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          exact ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf⟩
        · omega

/-- **Every earlier column has an ancestor station at its last slot.** -/
theorem station_column_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0⟩ :=
    station_slot_ancestor ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases hstep with ⟨hslot, -⟩ | ⟨-, hcol, hlast⟩
        · omega
        · by_cases hcb : c = before.column.val
          · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
              hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0⟩
          · rw [← hn] at ih
            obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf'⟩ :=
              ih _ (by omega) parent rfl before oldChoice hps c (by omega)
            exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
              hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
              hf'.trans (hf.trans hf0)⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The actual prefix of a TAKE station is a canonical current TAKE.** -/
theorem station_canonical_take (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W
        role.word.bits p s) :
    ∃ out events, Tile.Construction.Take.PrimeRecognition.CanonicalTakePrefix code hcode W
        role.word.bits p s
      (role.word.bits.take role.column.val ++ [role.trace.row.b]) out events := by
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by
    rw [hodd, hside]; rfl
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath
    Tile.Construction.Select.PrefixEffect.namedTakeB hpath
  have hr : role.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf role.trace.row.s := by
    have := take_source_keyed role.side role.odd role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : Tile.Construction.Select.PrefixEffect.EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
      Tile.Construction.Select.PrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  exact ⟨_, _, (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d W
      role.word.bits
    p s hEnc role.column.val role.trace.row hr hbit hk role.trace.writtenPrefix events hpath').mpr
    htake.2⟩

/-- **The column and candidate of an actual TAKE station** on an encoded word. -/
theorem station_take_candidate (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W
        role.word.bits p s)
    (d' : Fin 4) :
    ∃ k, k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      role.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length W k ∧
      ∃ t, Tile.Construction.Select.Sites.cand code code.tiles.length d' k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
            hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) := by
  obtain ⟨out, events, hc⟩ :=
    station_canonical_take code hcode role hodd htake d hside W p s hEnc
  obtain ⟨k, hk, hlen, t, hcand, hmem⟩ :=
    Tile.Construction.Select.Take.encodes_take_candidate code hcode W role.word.bits p s d' hEnc _ _
        _ hc
  refine ⟨k, hk, ?_, t, hcand, hmem⟩
  have hcol : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
      role.column.val + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
  omega

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Seed.Receiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The sender of an edge is one `segDir` step from its destination. -/
theorem parent_of_destination (e : R5Service.Edge) :
    Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir e.2).step
      (Tile.Construction.Model.ServiceInstallLayout.destination e) = e.1 := by
  obtain ⟨b, s⟩ := e
  simp only [Tile.Construction.Model.ServiceInstallLayout.destination,
      Tile.Construction.Select.CarriedWordSelection.segDir_eq,
    Direction.step_opposite, Tile.Construction.Select.PubSound.sideStep_eq_side4,
        Position.translate]
  change -(Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step +
      ((Tile.Construction.Select.CarriedWordSelection.side4 s).dir.step + b) = b
  abel

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

include hcode hseed

/-- The seed tile identifier is in range. -/
theorem seed_tileId_lt : (nativeSeedInput code hseed).tileId < code.tiles.length :=
  (nativeSeedInput code hseed).tileId_lt hcode

/-- **The anchored seed word encodes the seed record's SELECT row.** -/
theorem seed_word_encodes (branch : Fin 4) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      (seedQ6Word code hcode hseed branch).bits
      ((nativeSeedInput code hseed).tileId + 1) (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) :=
  Tile.Construction.Seed.Input.seedWord_encodes code hcode code.tiles.length _ _
    ⟨by omega, by have := seed_tileId_lt code hcode hseed; omega⟩

/-- The record of the seed tile identifier is the decoded seed tile. -/
theorem seed_recTile (h : 1 ≤ (nativeSeedInput code hseed).tileId + 1 ∧
      (nativeSeedInput code hseed).tileId + 1 ≤ code.tiles.length) :
    Tile.Construction.Select.CarriedWordSelection.recTile code
        ((nativeSeedInput code hseed).tileId + 1) h =
      code.tileOfId (nativeSeedInput code hseed).tileId := by
  have hlt := seed_tileId_lt code hcode hseed
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
    CanonicalTargetCode.tileOfId
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ hlt]

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

/-- **The seed source is represented in every producible state**, one
`segDir (sideIdx branch)` step from the branch's receiving block. -/
theorem seed_source_represented (branch : Fin 4) (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1
        (Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
            (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
          (seedQ6Receiver code hseed branch)) =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hpos := parent_of_destination
    ((nativeSeedInput code hseed).origin, Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  change Position.translate (Tile.Construction.Select.CarriedWordSelection.segDir
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)).step
      (seedQ6Receiver code hseed branch) = (nativeSeedInput code hseed).origin at hpos
  rw [hpos]
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact target_seed_origin code hcode hseed

end

end Tile.Construction.Seed.Receiver



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : Tile.Construction.Select.Select.Slot) (hx : x ∈
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = Tile.Construction.Select.Select.Mode.choice) : x.1 =
        Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((Tile.Construction.Family.Select.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = Tile.Construction.Select.Select.Mode.choice)) ||
          decide (x.1 = Tile.Construction.Select.Select.pos 0 (-1) 0)) = true := by
    intro side bp
    rw [Tile.Construction.Family.Select.evenData_slots side]
    cases bp <;> decide +kernel
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

/-- **The local position of an even TAKE station role** is its column's station origin
plus the choice cell `(0, -1, 0)`. -/
theorem take_localPosition (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) :
    role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  unfold SelectStationRole.localPosition
  rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt]
  congr 1
  apply choice_slot_pos role.side role.odd role.trace.row.b role.trace.row.bp hodd hb
  · exact List.getElem_mem _
  · have := htake.1
    simpa [Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
        SelectStationRole.station] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- A block cell at a bounded native offset: the block base plus the half shift plus the
offset. -/
theorem cellOf_blockOff (q : Position 3) (p : Position 3)
    (hb : Tile.Construction.Select.Sites.Bounded code.tiles.length p) :
    Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) q
        (Tile.Construction.Model.Repr.blockOff code.tiles.length p) =
      (fun i => Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale code.tiles.length) * q i +
        Tile.Construction.Model.Repr.halfScale code.tiles.length) + p := by
  funext i
  simp only [Blocks.cellOf, Pi.add_apply]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb]
  ring

/-- The race centre cell `(0, 0, -14)` is bounded. -/
theorem centre_bounded (n : Nat) :
    Tile.Construction.Select.Sites.Bounded n (Tile.Construction.Race.Generated.cellPos
        Tile.Construction.Race.Race.centreCell) := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  have h0 : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
      ![0, 0, -14] := by
    funext i; fin_cases i <;> rfl
  rw [h0]
  intro i
  fin_cases i <;> simp [hhalf] <;> omega

/-- The literal vector identity behind O1: centre offset, C′/D′ offset, minus the RET claim
cell, plus the station origin and choice cell, is the native commit cell. -/
theorem commit_vector (k : Nat) :
    Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell +
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0 -
          Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (Tile.Construction.Select.Sites.siteBit code.tiles.length
            (Tile.Construction.Model.Scale.widths code.tiles.length).1 k
            : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) =
      Tile.Construction.Select.Sites.commitNative code.tiles.length k := by
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hL := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have hC : receiverC code.tiles.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length := by
    unfold receiverC; rfl
  have hM : receiverM code.tiles.length = Tile.Construction.Model.PayloadScale.r5M
      code.tiles.length := by
    unfold receiverM; rfl
  have hH : receiverHeight code.tiles.length = Tile.Construction.Model.Scale.heightR5
      code.tiles.length := by
    unfold receiverHeight; rfl
  rw [hC, hM, hH]
  funext i
  fin_cases i <;>
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
        Tile.Construction.Select.Sites.commitNative,
      Tile.Construction.Model.Repr.selectCommitRel, Tile.Construction.Select.Select.pos,
          Tile.Construction.Race.Generated.pos,
      Tile.Construction.Race.Generated.cellPos, Tile.Construction.Race.Race.centreCell,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell, hA] <;> omega

/-- **O1: an even TAKE station of a receiver's SELECT is at the receiver's decoder station.**
A SELECT station role with the receiver's word, even parity and frame, whose current row
is a TAKE, at column `siteBit n W k` of an in-range site `k`, is placed at the positional
station cell of site `k` on side `2 + side` of the receiver's block. -/
theorem take_position (context : ReceiverContext code) (role : SelectStationRole)
    (hodd : role.odd = false) (hframe : role.frame = context.selectFrame hcode hseed)
    (htake : role.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : role.column.val =
      Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k) :
    role.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Select.Sites.station code.tiles.length (2 + context.side) k) := by
  set R : Position 3 →+ Position 3 := Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
      with hR
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, Tile.Construction.Return.RetNativeJ.rotP 2 context.side p = R p := fun p =>
    Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  have hcentre : context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) :=
    Tile.Construction.Prefix.ReceiverCentre.context_centre context
  have hpos : role.position =
      context.centre hcode hseed +
        (R (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
          R (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [take_localPosition role hodd htake, hframe]
    simp only
        [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame,
          Tile.Construction.Return.RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre, hcol]
  unfold Tile.Construction.Model.Repr.centerOff Tile.Construction.Select.Sites.station
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (Tile.Construction.Select.Sites.station_bounded _ _ k hk),
    Tile.Construction.Select.Origin.rotQn_eq_rotatePosition, ← commit_vector (code := code) k]
  have hz : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
      R (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) := by
    have h0 : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
        ![0, 0, -14] := by
      funext i; fin_cases i <;> rfl
    rw [h0, hR, Tile.Construction.Return.CdCoherence.rot_z]
  change _ = _ + R _
  conv_lhs => rw [hz]
  simp only [map_add, map_sub]
  abel

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Invariant.FirstDecodeLocal
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeLocal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- **The first-decode classifier for one event.**  Separation, entry stability at the
take station and the three event-local hypotheses give a legal target attachment of the
newly decoded tile.  This is `commitLegal_of_layout` with every premise used only at the
given event and its BEFORE state. -/
theorem canAttach_of_event (slice : Blocks.SliceEmbedding 2 3)
    (hsep : Separated L) (hstable : EntryStableAtStation L)
    {before after : S.State} (event : S.OneStepEvent before after)
    (hseed : SeedCentreFresh S L event) (hframe : TakeLastAt S L before)
    (hauth : TakeAuthAt hcode S L slice event)
    (htemp : code.temperature = 1)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 = (L.toRepresentation (targetDim := 2)).represented slice before.1)
    (q : Position 2) (tile : TileType 2 (GluePort code.Label))
    (howner : Tile.Blocks.ownerBlock scale event = slice.embed q)
    (h0 : L.decode (Blocks.extract scale before.1 (Tile.Blocks.ownerBlock scale event)) = none)
    (h1 : L.decode (Blocks.extract scale after.1 (Tile.Blocks.ownerBlock scale event)) =
        some tile) :
    (code.system hcode).CanAttach alpha q tile := by
  classical
  set b := Tile.Blocks.ownerBlock scale event with hb
  set c := Blocks.extract scale before.1 b with hc
  set x := Blocks.offset scale event.position with hx
  have hvac : c x = none := by
    simpa only [hc, hx, hb, Tile.Blocks.ownerBlock] using
      (Blocks.extract_address scale before.1 event.position).trans event.canAttach.2.1
  have hext : Blocks.extract scale after.1 b = c.place x event.tile :=
    Tile.Blocks.extract_ownerBlock scale event
  have h1' : L.decode (c.place x event.tile) = some tile := by
    rw [← hext]; exact h1
  rcases FirstDecode.firstDecode_cases L hvac h0 h1' with
    ⟨hxc, hs⟩ | ⟨hxc, _hs, d, k, _hd, hk, _he⟩ | ⟨hxc, σ, d, k, hcen, hs, hd, hk, he, hcase⟩
  · -- seed centre: excluded at this event
    exfalso
    rw [hseed hxc] at hs
    exact absurd hs (by simp)
  · -- claim centre: the take at station `k` predates the centre
    exfalso
    obtain ⟨hlt, ⟨ρ, hρ, htake⟩, _⟩ := hk
    have hne : L.station d k ≠ x := by
      rw [hxc]; exact hsep.station_ne_center d k hlt
    rw [Configuration.place_of_ne _ _ hne] at hρ
    obtain ⟨⟨σ, hσ⟩, _⟩ := hframe b d k ρ hlt hρ htake
    have : c L.center = some σ := hσ
    rw [show L.center = x from hxc.symm, hvac] at this
    exact absurd this (by simp)
  · have hlt : k < L.entryCount d := hk.1
    rcases hcase with ⟨hxs, htake⟩ | ⟨⟨ρ, hρ, htake⟩, j, hj, hxj⟩ | ⟨hkc, hec⟩
    · -- the SELECT take
      have hbirth : SelectBirth L (Blocks.extract scale before.1 (slice.embed q))
          (Blocks.offset scale event.position) event.tile d k := by
        rw [← howner]
        refine ⟨⟨σ, hcen, hs, hd⟩, hxs, hlt, htake, fun j hj => ?_⟩
        obtain ⟨σj, hσj, hp⟩ := hk.2.2 j hj
        have hne : L.station d j ≠ x := by
          rw [hxs]; exact hsep.station_ne_station d j k hj hlt
        rw [Configuration.place_of_ne _ _ hne] at hσj
        exact ⟨σj, hσj, hp⟩
      have hentry : L.entry d k (Blocks.extract scale before.1 (slice.embed q)) =
          some tile := by
        rw [← howner, ← he, hxs]
        exact (hstable d k c event.tile hlt).symm
      obtain ⟨e, u, hu, hmem⟩ := hauth q d k tile howner hbirth hentry
      obtain ⟨hstock, hbond⟩ := Tile.Construction.Encoding.SideEncoder.bindingSet_spec code hcode u
          e tile hmem
      refine canAttach_of_neighbour alpha q tile u e hstock htemp ?_ ?_ hbond
      · show alpha.1 q = none
        rw [hα]
        show L.decode (Blocks.extract scale before.1 (slice.embed q)) = none
        rw [← howner]; exact h0
      · rw [hα]; exact hu
    · -- late pass: the take at `k` was there while station `j < k` was vacant
      exfalso
      obtain ⟨_, hrest⟩ := hframe b d k ρ hlt hρ htake
      obtain ⟨hρj, _⟩ := hrest σ hcen hd
      obtain ⟨ρj', hρj'⟩ := hρj j hj
      have : c (L.station d j) = some ρj' := hρj'
      rw [← hxj, hvac] at this
      exact absurd this (by simp)
    · -- late entry: the entry was ready at the take, so it cannot change now
      exfalso
      obtain ⟨_, ⟨ρ, hρ, htake⟩, _⟩ := hkc
      obtain ⟨_, hrest⟩ := hframe b d k ρ hlt hρ htake
      obtain ⟨_, hready⟩ := hrest σ hcen hd
      have := hready x event.tile hvac
      rw [he, hec] at this
      exact absurd this (by simp)

/-- The positional take-last chronology at one state gives `TakeLastAt` when every entry
ignores the block content. -/
theorem takeLastAt_of_positional (hentry : ∀ d k c c', L.entry d k c = L.entry d k c')
    (st : S.State) (h : TakeLastPositionalAt S L st) : TakeLastAt S L st := by
  intro b d k τ hk hτ htake
  obtain ⟨hc, hrest⟩ := h b d k τ hk hτ htake
  exact ⟨hc, fun σ hσ hd => ⟨hrest σ hσ hd, fun _ _ _ => hentry _ _ _ _⟩⟩

end Generic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- L′ is separated. -/
theorem layoutStar_separated : Separated (layoutStar code hcode hseed) := by
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  exact Tile.Construction.Select.Sites.layoutSeparated code code.tiles.length _ _ _ _ _

/-- L′'s entry ignores the block content. -/
theorem layoutStar_entry (d : Fin 4) (k : Nat)
    (c c' : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale
        code.tiles.length))
      (TileType 3 (GluePort String))) :
    (layoutStar code hcode hseed).entry d k c = (layoutStar code hcode hseed).entry d k c' := by
  rw [layoutStar, Tile.Construction.Platform.Construction.entry_eq,
      Tile.Construction.Platform.Construction.entry_eq]

/-- **First-decode legality for one event of S***, in the exact form of the conclusion of
`first_decode_legality`, from the three event-local hypotheses. -/
theorem first_decode_of_event (htemp : code.temperature = 1)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hseedc : SeedCentreFresh (simulator code hcode hseed) (layoutStar code hcode hseed) event)
    (hframe : TakeLastPositionalAt (simulator code hcode hseed) (layoutStar code hcode hseed)
      before)
    (hauth : TakeAuthAt hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice event)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) :
    (code.system hcode).CanAttach alpha x tile := by
  have hR : representation code hcode hseed =
      (layoutStar code hcode hseed).toRepresentation (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR] at h0 h1 hα
  have howner : Tile.Blocks.ownerBlock (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      event =
      Tile.Construction.Encoding.GridLayout.slice.embed x := by
    refine (Tile.Blocks.changed_represented_maps_to_ownerBlock
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      ((layoutStar code hcode hseed).toRepresentation (targetDim := 2))
          Tile.Construction.Encoding.GridLayout.slice
      event x ?_).symm
    rw [h0, h1]; simp
  have h0' : (layoutStar code hcode hseed).decode
      (Blocks.extract _ before.1 (Tile.Blocks.ownerBlock
          (Tile.Construction.Model.Repr.blockScale code.tiles.length) event)) =
        none := by
    rw [howner]; exact h0
  have h1' : (layoutStar code hcode hseed).decode
      (Blocks.extract _ after.1 (Tile.Blocks.ownerBlock (Tile.Construction.Model.Repr.blockScale
          code.tiles.length) event)) =
        some tile := by
    rw [howner]; exact h1
  exact canAttach_of_event hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice (layoutStar_separated code hcode hseed)
    (fun d k c τ _ => layoutStar_entry code hcode hseed d k _ _) event hseedc
    (takeLastAt_of_positional (simulator code hcode hseed) (layoutStar code hcode hseed)
      (layoutStar_entry code hcode hseed) before hframe)
    hauth htemp alpha hα x tile howner h0' h1'

end Tile.Construction.Invariant.FirstDecodeLocal



end

-- source: Tile.Construction.Invariant.StationCell
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationCell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Take.Address

theorem commitNative_eq (n k : Nat) :
    Tile.Construction.Select.Sites.commitNative n k = commitCell n
        (Tile.Construction.Select.Sites.siteBit n (Tile.Construction.Model.Scale.widths n).1 k) :=
  rfl

/-- **Every column `m < L` has its commit cell strictly inside the block.** -/
theorem commitCell_bounded (n m : Nat) (hm : m < Tile.Construction.Model.Scale.wordLengthR5 n) :
    Tile.Construction.Select.Sites.Bounded n (commitCell n m) := by
  have hrad := (Tile.Construction.Model.Scale.radius_bounds n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2).1
  have hcl := Tile.Construction.Model.Scale.scaleR5_closed_form n
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  have ha : Tile.Construction.Model.Scale.radiusR5 n =
      Tile.Construction.Model.Scale.radius n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 :=
    rfl
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL, ← ha] at hrad
  intro i
  fin_cases i <;>
    simp [commitCell, Tile.Construction.Model.Repr.selectCommitRel,
        Tile.Construction.Race.Generated.pos, hhalf] <;> omega

/-- Distinct columns have distinct commit cells. -/
theorem commitCell_injective (n : Nat) : Function.Injective (commitCell n) := by
  intro m m' h
  have h0 := congrFun h 0
  simp [commitCell, Tile.Construction.Model.Repr.selectCommitRel,
      Tile.Construction.Race.Generated.pos] at h0
  omega

/-- Slot 8 of an even read-zero row is the commit cell `(0, -1, 0)`. -/
theorem commit_slot_eight (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem role.side
      role.trace.row.bp
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData role.side := by
    rw [hodd]; rfl
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
  simp only [SelectStationRole.station]
  have h8 : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hD, hb]; exact hget
  have h' : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hslot]; exact h8
  rw [(List.getElem_eq_iff role.slot.isLt).mpr h']

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The literal vector identity at an arbitrary column `m`. -/
theorem commit_vector_col (m : Nat) :
    Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell +
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0 -
          Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (m : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) =
      commitCell code.tiles.length m := by
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hL := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have hC : receiverC code.tiles.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length := by
    unfold receiverC; rfl
  have hM : receiverM code.tiles.length = Tile.Construction.Model.PayloadScale.r5M
      code.tiles.length := by
    unfold receiverM; rfl
  have hH : receiverHeight code.tiles.length = Tile.Construction.Model.Scale.heightR5
      code.tiles.length := by
    unfold receiverHeight; rfl
  rw [hC, hM, hH]
  funext i
  fin_cases i <;>
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
        commitCell,
      Tile.Construction.Model.Repr.selectCommitRel, Tile.Construction.Select.Select.pos,
          Tile.Construction.Race.Generated.pos,
      Tile.Construction.Race.Generated.cellPos, Tile.Construction.Race.Race.centreCell,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell, hA] <;> omega

/-- **The commit cell of an arbitrary SELECT column of a receiver.**  A station role with the
receiver's frame, even parity and the commit slot `(0, -1, 0)`, at column `m < L`, is placed
at the commit cell of `m` turned by side `2 + side`, inside the receiver's block. -/
theorem commit_position (context : ReceiverContext code) (role : SelectStationRole)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hloc : role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0)
    (hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length) :
    role.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (commitCell code.tiles.length role.column.val))) := by
  set R : Position 3 →+ Position 3 := Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
      with hR
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, Tile.Construction.Return.RetNativeJ.rotP 2 context.side p = R p := fun p =>
    Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  have hcentre : context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) :=
    Tile.Construction.Prefix.ReceiverCentre.context_centre context
  have hlp : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0 := by
    unfold SelectStationRole.localPosition
    rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt, hloc]
    rfl
  have hpos : role.position =
      context.centre hcode hseed +
        (R (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
          R (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [hlp, hframe]
    simp only
        [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame,
          Tile.Construction.Return.RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre]
  unfold Tile.Construction.Model.Repr.centerOff
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (Tile.Construction.Select.Sites.bounded_rotQn _
        (commitCell_bounded _ _ hm)),
    Tile.Construction.Select.Origin.rotQn_eq_rotatePosition, ← commit_vector_col (code := code)]
  have hz : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
      R (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) := by
    have h0 : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
        ![0, 0, -14] := by
      funext i; fin_cases i <;> rfl
    rw [h0, hR, Tile.Construction.Return.CdCoherence.rot_z]
  change _ = _ + R _
  conv_lhs => rw [hz]
  simp only [map_add, map_sub]
  abel

/-- **Identification with an advertised station.**  If the commit cell of column `m < L` of
side `d` in block `q` is the positional station cell of `(B, d, k)`, `k` in range, then
`B = q` and `m = siteBit n W k`. -/
theorem commitCell_station_eq (n : Nat) (q B : Position 3) (d : Fin 4) (m k : Nat)
    (hm : m < Tile.Construction.Model.Scale.wordLengthR5 n)
        (hk : k < Tile.Construction.Select.Sites.siteCount n)
    (h : Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.blockOff n (Tile.Construction.Select.Sites.rotQn d
            (commitCell n m))) =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) B
          (Tile.Construction.Select.Sites.station n d k)) :
    B = q ∧ m = Tile.Construction.Select.Sites.siteBit n (Tile.Construction.Model.Scale.widths n).1
        k := by
  have hq : q = B := by
    have := congrArg (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)) h
    simpa using this
  subst hq
  refine ⟨rfl, ?_⟩
  have h2 := Blocks.cellOf_injective _ q h
  unfold Tile.Construction.Select.Sites.station at h2
  have h3 := Tile.Construction.Select.Sites.blockOff_injOn
    (Tile.Construction.Select.Sites.bounded_rotQn _ (commitCell_bounded n m hm))
    (Tile.Construction.Select.Sites.station_bounded n d k hk) h2
  have h4 := Tile.Construction.Select.Sites.rotQn_injective _ h3
  rw [commitNative_eq] at h4
  exact commitCell_injective n h4

end Tile.Construction.Invariant.StationCell



end

-- source: Tile.Construction.Invariant.FirstDecodeChronology
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

theorem sideIdx_injective : Function.Injective Tile.Construction.Seed.MacroSeedLane.sideIdx := by
  intro a b h
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem q6Run_length (state : Tile.Construction.Prefix.State.State) (v : List Bool) :
    (q6Run state v).1.length = v.length := by
  induction v generalizing state with
  | nil => rfl
  | cons b v ih => simp [q6Run, ih]

/-- The receiver's original input has the native word length. -/
theorem original_length {code : CanonicalTargetCode 2} (context : ReceiverContext code) :
    context.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
  rw [context.word_eq]
  have h := context.fields.full_length
  change context.fields.word.length = _ at h
  rw [h]
  have hC : receiverC code.tiles.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length := by
    unfold receiverC; rfl
  rw [hC]
  exact Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length

theorem selectWord_length {code : CanonicalTargetCode 2} (context : ReceiverContext code) :
    context.selectWord.bits.length = Tile.Construction.Model.Scale.wordLengthR5
        code.tiles.length := by
  change (q6Run .head context.original.bits).1.length = _
  rw [q6Run_length, original_length]

/-- The commit slot of an even TAKE station role. -/
theorem take_station_local (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) :
    role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  apply Tile.Construction.Take.Address.choice_slot_pos role.side role.odd role.trace.row.b
      role.trace.row.bp
    hodd hb
  · exact List.getElem_mem _
  · have := htake.1
    simpa [Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
        SelectStationRole.station] using this

/-- The read bit of a station is its word bit at its column. -/
theorem station_read {role : SelectStationRole} {w : List Bool} (c : Nat)
    (hw : role.word.bits = w) (hc : role.column.val = c) :
    w[c]? = some role.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key role.word.bits role.column role.trace.row.b role.trace.read_eq.symm hw hc

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The station cell of a registered SELECT station with the commit slot, in its receiver's
block, and its presence before an event. -/
theorem station_present (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (hsub : Configuration.IsSubconfiguration before.1 after.1)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    {anc child : history.NonseedOccurrence} (hanc : Anc raw anc child)
    (hchild : before.1 (history.placement child).position = some (history.placement child).tile)
    (context : ReceiverContext code) {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration anc).source = .selectStation role choice)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hloc : role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0)
    (hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length) :
    ∃ ρ, before.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
              role.column.val)))) = some ρ := by
  have h := ancestor_present_producible htemp valid raw before hbefore hsub hanc hchild
  have hnode := (ancestry.registration anc).node_eq
  rw [hreg] at hnode
  have hpos : role.position = (history.placement anc).position := congrArg Prod.fst hnode
  rw [← Tile.Construction.Invariant.StationCell.commit_position hcode hseed context role hframe hloc
      hm, hpos]
  exact ⟨_, h⟩

/-- **The event places no seed-classified centre tile.** -/
theorem seedCentreFresh_of (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) :
    SeedCentreFresh (simulator code hcode hseed) (layoutStar code hcode hseed) event := by
  intro _
  have hafter : after.1 event.position = some event.tile := by
    rw [Tile.Blocks.event_after_raw_eq_place event]
    exact Configuration.place_same _ _ _
  have hseedp : (simulator code hcode hseed).seed event.position = none := by
    cases hs : (simulator code hcode hseed).seed event.position with
    | none => rfl
    | some τ =>
      have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
        event.position τ hs
      rw [event.canAttach.2.1] at this
      exact absurd this (by simp)
  obtain ⟨o, hpos, htile⟩ := exists_occurrence (history := history) hafter hseedp
  have := hnoSeed ancestry o
  rw [htile] at this
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  exact this

/-- **Every occupied in-range prime TAKE of the BEFORE state has its claim and all earlier
advertised stations occupied in the BEFORE state.** -/
theorem takeLastAt_before (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hread0 : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SiteBitsZero context) :
    TakeLastPositionalAt (simulator code hcode hseed) (layoutStar code hcode hseed) before := by
  have hsub : Configuration.IsSubconfiguration before.1 after.1 := by
    intro p t h
    rw [Tile.Blocks.event_after_raw_eq_place event]
    by_cases hp : p = event.position
    · subst hp; rw [event.canAttach.2.1] at h; exact absurd h (by simp)
    · rw [Configuration.place_of_ne _ _ hp]; exact h
  rw [layoutStar, Tile.Construction.Platform.Construction.layout_eq_positional]
  intro b d k τ hk hτ htake
  change k < Tile.Construction.Select.Sites.siteCount code.tiles.length at hk
  change before.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
    (Tile.Construction.Select.Sites.station code.tiles.length d k)) = some τ at hτ
  change Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k τ
      at htake
  set P := Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
    (Tile.Construction.Select.Sites.station code.tiles.length d k) with hP
  -- the TAKE is an occurrence of the AFTER history
  have hseedP : (simulator code hcode hseed).seed P = none := by
    cases hs : (simulator code hcode hseed).seed P with
    | none => rfl
    | some τ' =>
      have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore P τ' hs
      rw [hτ] at this
      cases Option.some.inj this
      exact (hseedNo P τ d k hs htake).elim
  obtain ⟨o, hopos, hotile⟩ := exists_occurrence (history := history) (hsub P τ hτ) hseedP
  have hchild : before.1 (history.placement o).position = some (history.placement o).tile := by
    rw [hopos, hotile]; exact hτ
  obtain ⟨role, choice, hreg, hIsTake, hodd, hside⟩ :=
    hclass ancestry o d k (by rw [hotile]; exact htake)
  obtain ⟨src, context, index, hanc, hsrc, hw, hs, hodd', hframe⟩ :=
    select_station_ancestor ancestry o role choice hreg
  have hd : d = 2 + context.side := by
    apply sideIdx_injective
    rw [← hside, hs]; rfl
  have hlenw : role.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [hw]; exact selectWord_length context
  have hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  -- the block and the column of the TAKE
  have hpos := Tile.Construction.Invariant.StationCell.commit_position hcode hseed context role
      hframe
    (take_station_local role hodd hIsTake) hm
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hposo : role.position = P := (congrArg Prod.fst hnode).trans hopos
  rw [hposo] at hpos
  have hPd : P = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) b
      (Tile.Construction.Select.Sites.station code.tiles.length (2 + context.side) k) := by
    rw [hP, hd]
  obtain ⟨hb, hcol⟩ := Tile.Construction.Invariant.StationCell.commitCell_station_eq
      code.tiles.length _ b
    (2 + context.side) _ k hm hk (hpos.symm.trans hPd)
  subst hb
  refine ⟨?_, fun σ _ _ j hj => ?_⟩
  · -- the claim
    obtain ⟨canc, hcanc, hcreg⟩ := claim_ancestor ancestry src context (.cd index) hsrc trivial
    have h := ancestor_present_producible htemp valid raw before hbefore hsub
      (hcanc.trans hanc) hchild
    have hnc := (ancestry.registration canc).node_eq
    rw [hcreg] at hnc
    have hcpos : context.centre hcode hseed = (history.placement canc).position :=
      congrArg Prod.fst hnc
    refine ⟨(history.placement canc).tile, ?_⟩
    change before.1 (context.centre hcode hseed) = _
    rw [hcpos]; exact h
  · -- the earlier station `j`
    have hjk := Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 hj
    obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1⟩ :=
      station_column_ancestor ancestry o role choice hreg _ (by rw [hcol]; exact hjk)
    have hz := hread0 src context index hsrc j (by omega)
      (by rw [selectWord_length]; omega)
    have hb1 : r1.trace.row.b = false := by
      have := station_read (role := r1) (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
      rw [List.getElem?_eq_getElem (by rw [selectWord_length]; omega), hz] at this
      exact (Option.some.inj this).symm
    have hodd1 : r1.odd = false := ho1.trans hodd
    have hlen8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side r1.odd).slots
        r1.trace.row.b
        r1.trace.row.bp).length := by
      have key : ∀ (o b : Bool), o = false → b = false →
          8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r1.side o).slots b
              r1.trace.row.bp).length := by
        intro o b ho hb
        subst ho; subst hb
        exact (List.getElem?_eq_some_iff.mp
          (Tile.Construction.Native.SelectClassifier.even_commit_getElem r1.side r1.trace.row.bp)).1
      exact key _ _ hodd1 hb1
    obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2⟩ :=
      station_slot_ancestor ancestry a1 r1 c1 hreg1 8 (by omega)
    have hb2 : r2.trace.row.b = false := by
      have := station_read (role := r2) (w := context.selectWord.bits) _
        (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
            (hw2.trans (hw1.trans hw)))
        (hcol2.trans hcol1)
      rw [List.getElem?_eq_getElem (by rw [selectWord_length]; omega), hz] at this
      exact (Option.some.inj this).symm
    have hodd2 : r2.odd = false := ho2.trans hodd1
    have hloc2 := Tile.Construction.Invariant.StationCell.commit_slot_eight r2 hodd2 hb2 hslot2
    have hm2 : r2.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      rw [hcol2, hcol1]; omega
    obtain ⟨ρ, hρ⟩ := station_present code hcode hseed htemp valid hbefore hsub ancestry
      (hanc2.trans hanc1) hchild context hreg2 (hf2.trans (hf1.trans hframe)) hloc2 hm2
    refine ⟨ρ, ?_⟩
    rw [hd, Blocks.extract_apply]
    rw [hcol2, hcol1] at hρ
    exact hρ

/-- **First-decode legality for one event of S***, with the seed-centre and take-last
hypotheses discharged: only authentication at the event's SELECT take remains, plus the
classification statements of lane C and the site-bit residual of lane (A). -/
theorem first_decode_of_take_auth (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hread0 : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SiteBitsZero context)
    (hauth : TakeAuthAt hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice event)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) :
    (code.system hcode).CanAttach alpha x tile :=
  first_decode_of_event code hcode hseed htemp event
    (seedCentreFresh_of code hcode hseed hnoSeed hbefore event ancestry)
    (takeLastAt_before code hcode hseed htemp valid hclass hseedNo hbefore event ancestry hread0)
    hauth x tile h0 h1 alpha hα

end Tile.Construction.Invariant.FirstDecodeChronology



end

-- source: Tile.Construction.Take.Auth
section

set_option autoImplicit false

namespace Tile.Construction.Take.Auth

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal Tile.Construction.Invariant.FirstDecodeChronology Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- **An encoded SELECT row reads `0` at every advertised site bit.** -/
theorem encodes_site_zero {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4}
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (k : Nat)
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hlt : Tile.Construction.Select.Sites.siteBit code.tiles.length W k < v.length) :
    v[Tile.Construction.Select.Sites.siteBit code.tiles.length W k]'hlt = false := by
  obtain ⟨-, dig, cb, probe, hF, hw, rfl⟩ := h
  set n := code.tiles.length with hn
  have hn0 : 0 < n := by
    unfold Tile.Construction.Select.Sites.siteCount at hk
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  set a := k / n / 4 with ha
  set b := k / n % 4 with hb
  set j := k % n with hj
  have h1 : k = n * (k / n) + j := (Nat.div_add_mod k n).symm
  have h2 : k / n = 4 * a + b := (Nat.div_add_mod (k / n) 4).symm
  have h3 : k / (4 * n) = a := by
    rw [ha, Nat.div_div_eq_div_mul, mul_comm]
  have hb4 : b < 4 := Nat.mod_lt _ (by norm_num)
  have hjn : j < n := Nat.mod_lt _ hn0
  have han : a < n := by
    rw [← h3]
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold Tile.Construction.Select.Sites.siteCount at hk
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring
  have hkey : 4 * n * (a + 1 - 1) + n * (⟨b, hb4⟩ : Fin 4).val + j = k := by
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]; ring
  have hW := Tile.Construction.Select.SiteIndex.written_site
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
    (Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe) W hF.1 hw
    (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s)) (a + 1) ⟨by omega, by
      show a + 1 ≤ code.tiles.length; omega⟩ ⟨b, hb4⟩ j hjn
  have hcn : (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).n =
      n := rfl
  rw [hcn, hkey] at hW
  simp only [Tile.Construction.Passes.Out.CarriedWord.selInMarks, reduceCtorEq, decide_false,
      Bool.and_false] at hW
  exact (List.getElem_eq_iff hlt).mpr hW

/-- The encoding of a receiver's input gives `SiteBitsZero` for its normalized word. -/
theorem siteBitsZero_of_encodes (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s) :
    SiteBitsZero context := by
  intro j hj hlt
  have h := Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  exact encodes_site_zero code hcode h j hj hlt

/-- **The seed branch supplies its source.** -/
theorem seed_sourceEncoded (before : (simulator code hcode hseed).State)
    (hbefore : (simulator code hcode hseed).Producible before)
    (context : ReceiverContext code)
    (hanch : SeedAnchored (hcode := hcode) (hseed := hseed) context) :
    SourceEncoded code hcode hseed before context := by
  obtain ⟨anchor, hword, hrecv, -⟩ := hanch
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits ((nativeSeedInput code hseed).tileId + 1)
      (Tile.Construction.Seed.MacroSeedLane.sideIdx anchor.branch) := by
    rw [hword]; exact Tile.Construction.Seed.Receiver.seed_word_encodes code hcode hseed
        anchor.branch
  refine ⟨_, _, hEnc, ?_⟩
  rw [hrecv, Tile.Construction.Seed.Receiver.seed_recTile code hcode hseed hEnc.1]
  exact Tile.Construction.Seed.Receiver.seed_source_represented code hcode hseed anchor.branch
      before hbefore

/-- Every registered receiver of an authenticated history has an encoded source, given the
lane-(A) residual for the receivers fed by an earlier TRAVEL route. -/
theorem sourceEncoded_of {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
    (src : history.NonseedOccurrence) (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length)
    (hsrc : (ancestry.registration src).source = .receiver context (.cd index)) :
    SourceEncoded code hcode hseed before context := by
  rcases receiver_input ancestry src context (.cd index) hsrc with hs | ht
  · exact seed_sourceEncoded code hcode hseed before hbefore context hs
  · exact hTravel src context index hsrc ht

/-- **Authentication at the event's SELECT take.** -/
theorem takeAuthAt_of (hclass : TakeClassification code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (hbefore : (simulator code hcode hseed).Producible before)
    (event : (simulator code hcode hseed).OneStepEvent before after)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hsource : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      SourceEncoded code hcode hseed before context) :
    TakeAuthAt hcode (simulator code hcode hseed) (layoutStar code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice event := by
  intro q d k t howner hbirth hentry
  have hL := Tile.Construction.Platform.Construction.layout_eq_positional code hcode hseed 0 []
  have hst : (layoutStar code hcode hseed).station =
      Tile.Construction.Select.Sites.station code.tiles.length := by
    rw [layoutStar, hL]; rfl
  have hcount : (layoutStar code hcode hseed).entryCount d =
      Tile.Construction.Select.Sites.siteCount code.tiles.length := by
    rw [layoutStar, hL]; rfl
  have htk : (layoutStar code hcode hseed).IsTake d k event.tile =
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k
          event.tile := by
    rw [layoutStar, hL]; rfl
  have hent : (layoutStar code hcode hseed).entry d k
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) before.1
        (Tile.Construction.Encoding.GridLayout.slice.embed q)) =
            Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
    rw [layoutStar, hL]; rfl
  have hat : Blocks.offset (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      event.position =
      Tile.Construction.Select.Sites.station code.tiles.length d k := by
    rw [← hst]; exact hbirth.at_station
  have hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length := by
    rw [← hcount]; exact hbirth.in_range
  have htake : Tile.Construction.Take.Prime.TakePrime
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k event.tile := by
    rw [← htk]; exact hbirth.take
  have hcand : Tile.Construction.Select.Sites.cand code code.tiles.length d k = some t := by
    rw [← hent]; exact hentry
  -- the event's TAKE is an occurrence of the AFTER history
  have hafter : after.1 event.position = some event.tile := by
    rw [Tile.Blocks.event_after_raw_eq_place event]
    exact Configuration.place_same _ _ _
  have hseedp : (simulator code hcode hseed).seed event.position = none := by
    cases hs : (simulator code hcode hseed).seed event.position with
    | none => rfl
    | some τ =>
      have := System.Produces.isSubconfiguration (simulator code hcode hseed) hbefore
        event.position τ hs
      rw [event.canAttach.2.1] at this
      exact absurd this (by simp)
  obtain ⟨o, hopos, hotile⟩ := exists_occurrence (history := history) hafter hseedp
  obtain ⟨role, choice, hreg, hIsTake, hodd, hside⟩ :=
    hclass ancestry o d k (by rw [hotile]; exact htake)
  obtain ⟨src, context, index, -, hsrc, hw, hside', hodd', hframe⟩ :=
    Tile.Construction.Select.Input.select_station_input ancestry o role choice hreg
  obtain ⟨p, s, hEnc, hrep⟩ := hsource src context index hsrc
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s := by
    rw [hw]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨k', hk', hcol, t', hcand', hmem⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate code hcode role hodd hIsTake
        (2 + context.side)
      (by rw [hside']; rfl) _ p s hEnc' d
  have hpos := Tile.Construction.Take.Address.take_position hcode hseed context role hodd hframe
      hIsTake k'
    hk' hcol
  have hd : d = 2 + context.side := by
    apply sideIdx_injective
    rw [← hside, hside']; rfl
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hposo : role.position = event.position := (congrArg Prod.fst hnode).trans hopos
  have hevent : event.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale
      code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed q)
          (Tile.Construction.Select.Sites.station code.tiles.length d k) := by
    rw [← hat, ← howner]
    exact (Blocks.cellOf_address _ _).symm
  rw [hposo, hevent, ← hd] at hpos
  have hq : Tile.Construction.Encoding.GridLayout.slice.embed q =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
    have := congrArg (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length))
        hpos
    simpa using this
  have hrq : context.receiver = q := (Tile.Construction.Encoding.GridLayout.slice.embed_injective
      hq).symm
  rw [hq] at hpos
  have hkk : k' = k := by
    have h2 := (Blocks.cellOf_injective _ _ hpos).symm
    rcases lt_trichotomy k' k with hlt | heq | hgt
    · exact absurd h2 (Tile.Construction.Select.Sites.station_ne_station code.tiles.length d hlt hk)
    · exact heq
    · exact absurd h2.symm (Tile.Construction.Select.Sites.station_ne_station code.tiles.length d
        hgt hk')
  subst hkk
  rw [hcand] at hcand'
  cases Option.some.inj hcand'
  refine ⟨Tile.Construction.Select.CarriedWordSelection.segDir s,
      Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1, ?_, hmem⟩
  rw [← hrq]
  have hR : representation code hcode hseed =
      (layoutStar code hcode hseed).toRepresentation (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [← hR]
  exact hrep

/-- **The conclusion of `first_decode_legality` for one event** from the lane-C
classification statements and the single lane-(A) residual `hTravel`: every receiver fed by
an earlier TRAVEL route has an encoded source already represented before the event. -/
theorem first_decode_of_residuals_proof (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) :
    (code.system hcode).CanAttach alpha x tile := by
  have hsource := sourceEncoded_of code hcode hseed hbefore ancestry hTravel
  refine first_decode_of_take_auth code hcode hseed htemp valid hclass hseedNo hnoSeed event
    hbefore ancestry (fun src context index hsrc => ?_)
    (takeAuthAt_of code hcode hseed hclass hbefore event ancestry hsource) x tile h0 h1 alpha hα
  obtain ⟨p, s, hEnc, -⟩ := hsource src context index hsrc
  exact siteBitsZero_of_encodes code hcode context hEnc

end Tile.Construction.Take.Auth



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Take in
open Tile.Construction.Take.Auth in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Native.CommitDecoder in
open Tile.Construction.Native.CommitLegal in
open Tile.Construction.Encoding.SideEncoder (bindingSet) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Invariant.ParentPresent in
open Tile.Construction.Invariant.SourceAncestry in
open Tile.Construction.Invariant.FirstDecodeLocal in
open Tile.Construction.Invariant.FirstDecodeChronology in
open Tile.Construction.Invariant.ReceiverInput in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1),
    (code.system hcode).CanAttach alpha x tile :=
  @Tile.Construction.Take.Auth.first_decode_of_residuals_proof
end
