-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.oddsel_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T06:27:38.92915+00:00
-- url     : https://prove2.me/submissions/14f25401-c8d3-4c88-b906-a8c74d0b0e9b

import Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
import Definitions.hex_a3.hex_f3.Def_Tile_Construction_Odd_CbpRegistration_part2
import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_ba.hex_f4.Thm_Tile_Construction_Odd_SlotReceiver_slot_star_fibre
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Computability.Primrec.List
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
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
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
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
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Tactic.SplitIfs
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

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

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

end LocatedTree

end Tile.Checker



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

/-- **`p` has `n` as a neighbour exactly when `n` has `p` as one**, along the
opposite direction.  This is the whole of why a placement's blast radius is the
six cells around it. -/
theorem nbr_opposite_nbr (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e.opposite) e = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

theorem nbr_eq_iff (p n : Geometry.Position d) (e : Geometry.Direction d) :
    nbr p e = n ↔ p = nbr n e.opposite := by
  constructor
  · rintro rfl
    rw [nbr_nbr_opposite]
  · rintro rfl
    exact nbr_opposite_nbr n e

variable {Label : Type*} [DecidableEq Label]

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

end PortIndex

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

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

theorem mem_selIndex_lookup (S : System 3 Label) (key : PortKey 3 Label) (v : PTile) :
    v ∈ (selIndex S).lookup key ↔ v ∈ S.tileSet ∧ v key.1 = key.2 := by
  unfold PortIndex.lookup
  split_ifs with hk
  · simp [selIndex]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hv hvk
    apply hk
    simp only [selIndex, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨v, hv, key.1, by rw [hvk]⟩

/-- The receivers through `selIndex` of a labelled face. -/
theorem mem_indexedIncoming (S : System 3 Label) (hS : S.glue = physics) (u : PTile)
    (o : Direction 3) (L : Label) (hu : u o = some L) (v : PTile) :
    v ∈ indexedIncoming S (selIndex S) u o ↔ v ∈ S.tileSet ∧ v o.opposite = some L := by
  unfold indexedIncoming
  rw [hu]
  simp only [hS, physics, Nat.lt_irrefl, zero_lt_one, if_true]
  exact mem_selIndex_lookup S _ v

namespace Data

variable (D : Data)

/-- **Who can receive a stock-class face.**  A tile of the system carrying a
stock class `c` at `q` (not a launch label at `+z`) is a shape tile at some
row whose slot is a site of `c`, or an extra tile with `q` an extra direction
of `c`. -/
theorem fibre_cases (S : System 3 Label) (hfor : D.Foreign S) (hC : D.Complete)
    (v : PTile) (hv : v ∈ S.tileSet) (q : Direction 3) (c : ℕ) (vals : List ℕ)
    (hq : v q = some (c, vals)) (hc : c < D.nClasses) (hnl : ¬ (q = zp ∧ c = D.launchClass)) :
    (∃ r' ∈ D.rows, ∃ x ∈ D.slots r'.b r'.bp, v = D.tile x.2.1 r' ∧
      ((r'.b, r'.bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c ∧
      ∃ A', x.2.1.face q = some (c, A') ∧ A'.map (evalSel D.keyOf r') = vals) ∨
    (v ∈ D.extras ∧ q ∈ D.extraDirs c) := by
  rcases hfor v hv with hs | hf
  · rcases (D.mem_stock v).1 hs with ⟨r', hr', x, hx, rfl⟩ | he
    · left
      rw [tile_apply] at hq
      cases hface : x.2.1.face q with
      | none => rw [hface] at hq; simp at hq
      | some f =>
          obtain ⟨c', A'⟩ := f
          rw [hface] at hq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, hvals⟩ := hq
          have hcl : x.2.1.classAt q = some c' := by simp [Kind.classAt, hface]
          exact ⟨r', hr', x, hx, rfl, (hC.slots _ _ x hx q c' hcl).2, A', hface, hvals⟩
    · right
      exact ⟨he, (hC.extras v he q (c, vals) hq).2⟩
  · exact absurd (hf q (c, vals) hq hc) hnl

theorem uniqueB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (o : Direction 3) (κ κ' : Kind) (h : D.uniqueB o κ κ' = true)
    (r : Row) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsites⟩, hextra⟩, hclosed⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : x.2.1 = κ' := by simpa using hsites _ hsite
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          exact D.closedB_sound κ' A hclosed r r' hvals
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

theorem uniqueRowB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp : Bool) (o : Direction 3) (κ κ' : Kind)
    (h : D.uniqueRowB b bp o κ κ' = true) (r : Row) (hr : r ∈ D.rows) (hb : r.b = b)
    (hbp : r.bp = bp) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueRowB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsA⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · rcases hsites _ hsite with hz | ⟨⟨hzb0, hzbp0⟩, hk0⟩
          · exact absurd rfl hz
          have hzb : r'.b = b := hzb0
          have hzbp : r'.bp = bp := hzbp0
          have hk : x.2.1 = κ' := hk0
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          have hsv : evalSel D.keyOf r' Sel.s = evalSel D.keyOf r Sel.s :=
            (List.map_inj_left.mp hvals) Sel.s hsA
          have := D.row_eq_of_opts hfun r r' hr hr' hsv (hzb.trans hb.symm)
            (hzbp.trans hbp.symm)
          rw [this]
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

theorem choiceB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (b : Bool) (o : Direction 3) (κ : Kind) (h : D.choiceB b o κ = true)
    (r : Row) (hr : r ∈ D.rows)
    (hmem : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = D.choiceTiles r.s b := by
  unfold choiceB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hc⟩, hnl⟩, hsites⟩, hextra⟩, hf0⟩, hf1⟩ := h
      subst hA
      have hu : D.tile κ r o = some (c, [r.s]) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu]
      simp only [choiceTiles, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : r'.b = b ∧ x.2.1 = D.choiceKind r'.b r'.bp := by
            simpa using hsites _ hsite
          obtain ⟨hb, hkind⟩ := hk
          subst hb
          have hface := hA'
          rw [hkind] at hface
          have hcases : A' = [Sel.s] := by
            cases hbp : r'.bp
            · rw [hbp, hf0] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
            · rw [hbp, hf1] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
          subst hcases
          simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hvals
          have hopt := ((D.mem_rows r').1 hr').2
          refine ⟨(r'.bp, r'.t), ?_, ?_⟩
          · rw [← hvals]; exact hopt
          · rw [hkind]
            obtain ⟨s', b', bp', t'⟩ := r'
            simp only at hvals ⊢
            subst hvals
            rfl
        · exact absurd hdir hextra
      · rintro ⟨o', ho', rfl⟩
        refine ⟨hmem o' ho', ?_⟩
        rw [tile_apply]
        cases hbp : o'.1
        · rw [hf0]; rfl
        · rw [hf1]; rfl

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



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

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

/-- Twelve fixed names, one per used state number (`stationPositiveQOrder_size`), and `halt`. -/
theorem keyNames_size : keyNames.size = 2912 := by
  have h := stationPositiveQOrder_size
  simp [stationPositiveQOrder] at h
  simp [keyNames, h]

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem noOcc_of_noStartIn {p pat : String} (h : NoStartIn p pat) : NoOcc p pat := by
  intro q hq _
  obtain ⟨k, hk, -, hne⟩ := h q hq
  exact ⟨k, hk, hne⟩

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

/-- A character `z` with `isSep z` is `,` or `]`. -/
theorem isSep_cases {z : Char} (h : isSep z = true) : z = ',' ∨ z = ']' := by
  simpa [isSep] using h

theorem keyNames_toList : keyNames.toList = keyFixed ++ usedQOrder.map dq ++ ["halt"] := by
  have hdq : (fun n : ℕ => "dormant-q" ++ toString n) = dq := rfl
  have hfix : (["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out",
      "dormant-H.pa", "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"] : List String) =
      keyFixed := rfl
  simp only [keyNames, List.toList_toArray, hdq, hfix]

/-- The byte conditions and the strict order of the thirteen literal key names. -/
theorem keyLit_ok : ((keyFixed ++ ["halt"]).map bytesN).all keyOK = true ∧
    chainN ((keyFixed ++ ["halt"]).map bytesN) = true := by
  decide +kernel

/-- A byte absent from `bytesN x`. -/
theorem noByte_of_bytesN {b : UInt8} {x : String} (h : (bytesN x).contains b.toNat = false) :
    NoByte b x := by
  intro i hi he
  have hm : b.toNat ∈ bytesN x := by
    unfold bytesN
    refine List.mem_map.mpr ⟨b, ?_, rfl⟩
    rw [← he, ByteArray.getElem_eq_getElem_data]
    exact Array.getElem_mem_toList _
  simp [hm] at h

/-- The bytes of each character of a string are among its bytes. -/
theorem char_bytes {x : String} {z : Char} (hz : z ∈ x.toList) :
    ∀ b ∈ String.utf8EncodeChar z, b.toNat ∈ bytesN x := by
  intro b hb
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hz
  have hx : x.toByteArray = List.utf8Encode x.toList := by
    conv_lhs => rw [← String.ofList_toList (s := x)]
    exact String.toByteArray_ofList
  unfold bytesN
  rw [hx, hl, List.utf8Encode_append, List.utf8Encode_cons, List.utf8Encode_singleton]
  simp only [ByteArray.data_append, Array.toList_append, List.map_append, List.mem_append]
  refine Or.inr (Or.inl ?_)
  rw [List.toList_data_toByteArray]
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem sep_of_bytes {x : String} (h44 : (bytesN x).contains 44 = false)
    (h93 : (bytesN x).contains 93 = false) : ∀ z ∈ x.toList, isSep z = false := by
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · have h := char_bytes hz 44 (by decide)
      exact absurd (by simpa using h : 44 ∈ bytesN x) (by simpa using h44)
    · have h := char_bytes hz 93 (by decide)
      exact absurd (by simpa using h : 93 ∈ bytesN x) (by simpa using h93)

/-- A key name with the byte conditions has what the spelling needs. -/
theorem lit_nameP (x : String) (hk : keyOK (bytesN x) = true) : NameP true x := by
  simp only [keyOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨h123, h66⟩, h44⟩, h93⟩, h70⟩ := hk
  refine ⟨noByte_of_bytesN (b := 123) h123, noByte_of_bytesN (b := 66) h66,
    fun h => absurd h (by decide), fun _ => ?_, sep_of_bytes h44 h93⟩
  rcases h70 with h70 | h70
  · exact noStartIn_of_noByte' 70 h0FUP hbFUP
      ((noByte_of_bytesN (b := 70) h70).append (by decide))
  · have hx : x = "FUP" := by
      apply String.toByteArray_inj.mp
      apply ByteArray.ext
      apply Array.toList_inj.mp
      have hinj : Function.Injective UInt8.toNat := fun _ _ h => UInt8.toNat_inj.mp h
      apply List.map_injective_iff.mpr hinj
      change bytesN x = bytesN "FUP"
      rw [h70]
      decide
    rw [hx]
    decide

/-- A digit character is not a separator. -/
theorem sep_toString (n : ℕ) (z : Char) (hz : z ∈ (toString n).toList) : isSep z = false := by
  have hd : z.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
      (by simpa using hz)
  cases hs : isSep z with
  | false => rfl
  | true => rcases isSep_cases hs with rfl | rfl <;> exact absurd hd (by decide)

/-- A numbered key name has what the spelling needs: `dormant-q` and digits carry no `{`, `B`, `F`,
`,`, `]`. -/
theorem dq_nameP (n : ℕ) : NameP true (dq n) := by
  rw [show dq n = "dormant-q" ++ toString n from rfl]
  have h70 : NoByte 70 ("dormant-q" ++ toString n) :=
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)
  refine ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
    NoByte.append (by decide) (noByte_toString 66 (by decide) n), fun h => absurd h (by decide),
    fun _ => noStartIn_of_noByte' 70 h0FUP hbFUP (h70.append (by decide)), ?_⟩
  intro z hz
  rw [String.toList_append, List.mem_append] at hz
  rcases hz with hz | hz
  · have hl : "dormant-q".toList = ['d', 'o', 'r', 'm', 'a', 'n', 't', '-', 'q'] := by
      first | rfl | decide +kernel
    rw [hl] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    rcases List.mem_cons.mp hz with rfl | hz
    · decide
    exact nomatch hz
  · exact sep_toString n z hz

theorem key_nameP (a : ℕ) (ha : a < keyNames.size) : NameP true keyNames[a] := by
  have hm : keyNames[a] ∈ keyNames.toList := Array.getElem_mem_toList _
  rw [keyNames_toList, List.mem_append, List.mem_append, List.mem_map] at hm
  have hlit : ∀ x ∈ keyFixed ++ ["halt"], NameP true x := fun x hx =>
    lit_nameP x (List.all_eq_true.mp keyLit_ok.1 (bytesN x) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  rcases hm with (hm | ⟨n, -, hn⟩) | hm
  · exact hlit _ (List.mem_append_left _ hm)
  · rw [← hn]
    exact dq_nameP n
  · exact hlit _ (List.mem_append_right _ hm)

end Tile.Construction.Select.SpellInj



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

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

namespace Occurrence

variable {D : Data}

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

/-- The predecessor accessor has no default at a noninitial occurrence. -/
theorem previous_at (o : Occurrence D) (h : o.index ≠ 0) :
    (D.slots o.row.b o.row.bp)[o.index - 1]? = some o.previous := by
  have hi : o.index - 1 < (D.slots o.row.b o.row.bp).length := by
    have := o.index_lt
    omega
  simp only [previous, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem sourcePred_zero (o : Occurrence D) (h : o.index = 0) :
    o.sourcePred = zm := by
  simp only [sourcePred, h, if_pos]

/-- A designated predecessor is determined by the exact preceding slot,
without a face-classifier or an orientation assumption. -/
theorem sourcePred_succ (o : Occurrence D) (j : Nat) (x : Slot)
    (hj : o.index = j + 1) (hx : (D.slots o.row.b o.row.bp)[j]? = some x) :
    o.sourcePred = (routeDirection x.1 o.slot.1).opposite := by
  have hn : o.index ≠ 0 := by omega
  rw [sourcePred, if_neg hn]
  simp only [previous, hj, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD, hx, Option.getD_some]

end Occurrence

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Orientation.SelectKeyedTail
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Orientation.SelectKeyedFibre

open Tile.Construction.Labels.SelExhaustion (σk σk_opp σk_symm)

namespace KR

end KR

/-- The source role receiving tailEdge zero from below is exactly tailRest
zero. The impossible producing alternative points upward. -/
theorem tail_zero_role (r : KR.Role)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces r
      Tile.Construction.Select.Select.zm = some (.tailEdge 0)) :
    r = .tailRest 0 := by
  have hs := Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r)
      Tile.Construction.Select.Select.zm (.tailEdge 0) h
  rcases hs with ⟨hr, _⟩ | he
  · change Tile.Construction.Passes.Out.BtermLiftJ.RT.role r =
      Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.tailRest 0) at hr
    exact Tile.Construction.Passes.Out.BtermLiftJ.RT.role.inj hr
  · change Tile.Construction.Select.Select.zm = Tile.Construction.Select.Select.zp at he
    have hsign := congrArg Direction.sign he
    cases hsign

end Tile.Construction.Orientation.SelectKeyedTail



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_ym (κ : Kind) : κ.face ym = κ.fym := rfl

theorem face_zm (κ : Kind) : κ.face zm = κ.fzm := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Orientation.SelectOddExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry

open Tile.Checker.CBPDescriptor (Template)

open Tile.Construction.Select.StoreSpelling (NoB NoByte pos_append_left replace_one noStartIn_of_noByte' h0FUP hbFUP)

open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)

open Tile.Construction.Orientation.SelectExtras (keyCode)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

/-- Exact projection of the installed extras. The elbow transformation
leaves this field unchanged by definition. -/
theorem extras_eq (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, Tile.Construction.Select.Select.mk]

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

theorem source_output (key : Key) :
    sourceHead key zp = some (keyCode key, []) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, Tile.Construction.Select.Select.mk, xm, xp, ym, yp, zm, zp]

/-- A nonblank actual extra is one of the four semantic head constructors;
no extra or physical alias is discarded from the membership hypothesis. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).extras)
    (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

/-- Four exact tree lookups; no array is materialized to reach an entry. -/
theorem output_template (key : Key) :
    Tile.Construction.Family.SelectSpelling.oddTemplates[keyCode key]? =
      some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
  change (Tile.Construction.Family.SelectSpelling.oddTemplatesDescTree.render
      Template.render).toList.toArray[keyCode key]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq]
  cases key <;> rfl

theorem keyCode_lt (key : Key) :
    keyCode key < Tile.Construction.Family.SelectSpelling.keyNames.size := by
  rw [Tile.Construction.Select.StoreSpelling.keyNames_size]
  cases key <;> simp [keyCode]

theorem keyName_get (key : Key)
    (h : keyCode key < Tile.Construction.Family.SelectSpelling.keyNames.size) :
    Tile.Construction.Family.SelectSpelling.keyNames[keyCode key]'h = keyName key := by
  cases key <;> rfl

/-- Reuse the existing key-name certificate at the four actual key indices. -/
theorem key_name_facts (key : Key) :
    Tile.Construction.Select.SpellInj.NameP true (keyName key) := by
  have h := Tile.Construction.Select.SpellInj.key_nameP (keyCode key) (keyCode_lt key)
  rwa [keyName_get] at h

theorem output_prefix_noB : NoB ":edge[tail,o,0]#" :=
  ⟨Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl),
    Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl),
    Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl)⟩

/-- A terminal FUP key is shorter than FUP0; the other three key constructors
contain no F. This only distinguishes the four semantic key strings. -/
theorem key_noOcc (key : Key) : Tile.Construction.Select.SpellInj.NoOcc (keyName key)
    "FUP0" := by
  cases key with
  | fup =>
      intro q _ hlen
      change q + 4 ≤ 3 at hlen
      omega
  | align | pace | bterm =>
      apply Tile.Construction.Select.SpellInj.noOcc_of_noStartIn
      apply noStartIn_of_noByte' 70 h0FUP hbFUP
      exact Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl)

/-- Associate the existing side theorem at its fixed BF prefix before any
symbolic key or decimal text is exposed. -/
theorem side_tail_source (k : Fin 4) (tail : String)
    (hpos : 0 < tail.utf8ByteSize) (hB : NoByte 66 tail)
    (hF : Tile.Construction.Select.SpellInj.NoOcc tail "FUP0") :
    Tile.Construction.Family.SelectSpelling.sideSpell k ("c43-r1-BF0" ++ tail) =
      "c43-r1-BF" ++ toString k.val ++ tail := by
  have hs := Tile.Construction.Select.SpellInj.side_tail k tail hpos hB hF
  have hprefix : "c43-r1-" ++ "BF" = "c43-r1-BF" := rfl
  simpa only [← String.append_assoc, hprefix] using hs

/-- The four actual low-class templates spell the odd tail-zero labels.
The native equation uses only its point lookup; side transport is structural. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell k (true, (keyCode key, [])) =
      spell k true key (.tailEdge 0) := by
  have ht := output_template key
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? true (keyCode key, []) =
      some ("c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
    have ht' : (if true = true then Tile.Construction.Family.SelectSpelling.oddTemplates
        else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyCode key]? =
          some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := ht
    unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
    generalize (if true = true then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if true = true then Tile.Construction.Family.SelectSpelling.oddPrivate
      else Tile.Construction.Family.SelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  have hs := side_tail_source k (":edge[tail,o,0]#" ++ keyName key)
    (pos_append_left _ (by change 0 < 16; omega))
    (output_prefix_noB.2.1.append (key_name_facts key).b66)
    (Tile.Construction.Select.SpellInj.noOcc_append
      (noStartIn_of_noByte' 70 h0FUP hbFUP output_prefix_noB.2.2) (key_noOcc key))
  change Tile.Construction.Family.SelectSpelling.sideSpell k
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? true (keyCode key, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hzero : toString (0 : Nat) = "0" := rfl
  have hstr : ∀ s : String, toString s = s := fun _ => rfl
  have hspell : "c43-r1-BF" ++ toString k.val ++
      (":edge[tail,o,0]#" ++ keyName key) = spell k true key (.tailEdge 0) := by
    apply String.toList_injective
    simp only [spell, stem, Tile.Construction.Family.SelectKeyedRoute.parityName,
      hzero, hstr, ↓reduceIte, String.toList_append, List.append_assoc] <;> rfl
  exact hs.trans hspell

end Tile.Construction.Orientation.SelectOddExtras



end

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem swapFace_involutive (e : Direction 3) : swapFace (swapFace e) = e := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem swapFace_opposite (e : Direction 3) :
    swapFace e.opposite = (swapFace e).opposite := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem faceFor_involutive (l : Label) (e : Direction 3) :
    faceFor l (faceFor l e) = e := by
  unfold faceFor
  split_ifs
  · exact swapFace_involutive e
  · rfl

theorem faceFor_opposite (l : Label) (e : Direction 3) :
    faceFor l e.opposite = (faceFor l e).opposite := by
  unfold faceFor
  split_ifs
  · exact swapFace_opposite e
  · rfl

/-- All four installed sides have these same symbolic shape constructors;
only their row-machine objects differ. No row list is expanded. -/
theorem source_slots (side : Fin 4) (read write : Bool) :
    (Tile.Construction.Family.Select.oddData side).slots read write = BF0o.slots read write := by
  fin_cases side <;> rfl

/-- The untouched source suffix has three structural regions: the
west store column above height one, the far guide, and the eastern route.
This projects scalar coordinates of the original shapes only. -/
theorem tail_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11) :
    (x.1 0 = -1 ∧ 2 ≤ x.1 2) ∨ 17 ≤ x.1 1 ∨ 2 ≤ x.1 0 := by
  rw [source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The removed cell has just its two original store neighbours among all
source slots. Only the first eleven slots need individual positions; the
whole remaining suffix is excluded by its structural slab. -/
theorem removed_neighbours (side : Fin 4) (read write : Bool)
    (p : Position 3) (e : Direction 3)
    (hp : p ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).map Prod.fst)
    (hit : nbr p e = anchor read + pos (-1) 0 0) :
    (p = anchor read ∧ e = xm) ∨
      (p = anchor read + pos (-1) 0 1 ∧ e = zm) := by
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    have hpos := (nbr_eq_iff p _ e).mp hit
    subst p
    obtain ⟨axis,sign⟩ := e
    cases read <;> cases write <;> fin_cases axis <;> cases sign
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,nbr,Position.translate,Direction.step,Direction.opposite,
      AxisSign.opposite,AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,
          Fin.ext_iff,pos,funext_iff,
      Fin.forall_fin_succ,xm,zm] at hp ⊢
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    have hpos := (nbr_eq_iff x.1 _ e).mp hit
    have near := near_removed read e
    rw [← hpos] at near
    rcases slab with ⟨h1,h2⟩ | h | h <;> omega

theorem source_sites (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).sites = BF0o.sites := by
  fin_cases side <;> rfl

/-- Completeness of the original symbolic site index confines every moved
label to one of the three original store constructors. Only the eight
original class slices are projected; machine rows are not inspected. -/
theorem moved_kind_at_store (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) (hc : movedClass c) :
    ∃ j : Nat, j < 3 ∧
      (((Tile.Construction.Family.Select.oddData side).slots read write)[8+j]?).map
        (fun z => z.2.1) = some x.2.1 := by
  have hC := Data.complete_of_completeB _ (Tile.Construction.Passes.Cbp.StationLinks.odd_wf
      side).complete
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := (hC.slots read write x hx e c hclass).2
  unfold Data.sitesOf at hs
  rw [source_sites] at hs
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change _ ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  all_goals rcases hs with ⟨hr,hw,_,hk,_⟩ | ⟨hr,hw,_,hk,_⟩
  all_goals subst read; subst write; rw [hk]; fin_cases side
  all_goals first
    | exact ⟨0,by omega,rfl⟩
    | exact ⟨1,by omega,rfl⟩
    | exact ⟨2,by omega,rfl⟩

/-- A constructor carrying a moved class cannot occur in the untouched prefix
or suffix. Projecting its one source marker avoids comparing whole
tiles or evaluating any rows. -/
theorem untouched_no_moved (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) : ¬ movedClass c := by
  intro moved
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨j,hj,hkind⟩ := moved_kind_at_store side read write x hxall e c selectors hf moved
  have hm : marker j x.2.1 ∈
      (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
        ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map
          (fun z => marker j z.2.1) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [source_slots] at hm hkind
  cases read <;> cases write <;> interval_cases j
  all_goals change some _ = some _ at hkind
  all_goals have hk := Option.some.inj hkind
  all_goals rw [← hk] at hm
  all_goals simp only [marker,BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.map,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.map_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Nat.reduceEqDiff,ite_true,ite_false] at hm
  all_goals repeat' rcases hm with hm | hm
  all_goals cases hm

theorem transport_of_forwards {old new : PTile}
    (forward : ∀ e l, old e = some l → new (faceFor l e) = some l)
    (backward : ∀ e l, new e = some l → old (faceFor l e) = some l) :
    TileTransport old new := by
  intro e l
  constructor
  · exact backward e l
  · intro h
    simpa only [faceFor_involutive] using forward (faceFor l e) l h

theorem sa_tile_transport (a q : Label)
    (ha : movedClass a.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk (some a) (some q) none none none none)
      (mk none (some q) none none none (some a)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem middle_tile_transport (a b : Label)
    (ha : movedClass a.1) (hb : movedClass b.1) :
    TileTransport (mk none (some a) none none none (some b))
      (mk (some b) none none none (some a) none) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hb,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem sb_tile_transport (b q : Label)
    (hb : movedClass b.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk none none none none (some b) (some q))
      (mk none (some b) none none none (some q)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,hb,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem tile_eq_mk (D : Data) (k : Tile.Construction.Select.Select.Kind) (r : Row) :
    D.tile k r = mk
      (k.fxm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fxp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fym.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fyp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzp.map fun f => (f.1,f.2.map (evalSel D.keyOf r))) := by
  funext e
  unfold Data.tile Kind.face mk
  split_ifs <;> rfl

/-- All three original store tiles obey the same full-tile transport for
arbitrary row states. The matched source constructors are projected before
evaluating their symbolic faces. -/
theorem actual_store_transport (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile a.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile b.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile c.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1) r) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [tile_eq_mk,Tile.Construction.Passes.Cbp.Elbow.saKind,
      Tile.Construction.Passes.Cbp.Elbow.elbowKind,Tile.Construction.Passes.Cbp.Elbow.sbKind,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    Option.map_none,Option.map_some,List.map_cons,List.map_nil,evalSel]
  all_goals constructor
  all_goals first
    | (apply sa_tile_transport <;> simp [movedClass])
    | constructor
  all_goals first
    | (apply middle_tile_transport <;> simp [movedClass])
    | (apply sb_tile_transport <;> simp [movedClass])

theorem slot_preimage (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp) :
    ∃ y ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp,
      TileTransport ((Tile.Construction.Family.Select.oddData side).tile y.2.1 r)
        ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have hr : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  rw [hn,List.mem_append] at hx
  rcases hx with hp | hp
  · refine ⟨x,List.mem_of_mem_take hp,?_⟩
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inl hp)) e cls selectors hf
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ⟨a,ha,ht.1⟩
    · exact ⟨b,hb,ht.2.1⟩
    · exact ⟨c,hc,ht.2.2⟩
    · have htail : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 :=
        hr.symm ▸ hp
      refine ⟨x,List.mem_of_mem_drop htail,?_⟩
      apply untouched_tile
      intro e cls selectors hf
      exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inr htail)) e cls selectors
          hf

theorem extras_transport (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).extras) : TileTransport v v := by
  have he : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
    fin_cases side <;> rfl
  rw [he] at hv
  change v ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
    mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,movedClass,BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,
    BF0o.headFUP,BF0o.headbterm,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every tile in the entire original elbowed numeric stock has a full-tile
old-stock preimage. Original extras are included explicitly. -/
theorem stock_preimage (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) :
    ∃ u ∈ (Tile.Construction.Family.Select.oddData side).stock, TileTransport u v := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock v).mp hv with
    ⟨r,hr,x,hx,rfl⟩ | hextra
  · rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
    obtain ⟨y,hy,ht⟩ := slot_preimage side r x hx
    exact ⟨(Tile.Construction.Family.Select.oddData side).tile y.2.1 r,
      (Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr y hy,ht⟩
  · exact ⟨v,((Tile.Construction.Family.Select.oddData side).mem_stock v).mpr (Or.inr hextra),
      extras_transport side v hextra⟩

/-- The three store positions are absent from the untouched source part. -/
theorem untouched_positions (side : Fin 4) (read write : Bool) (p : Position 3)
    (hp : p ∈ (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map Prod.fst) :
    p ≠ anchor read ∧ p ≠ anchor read + pos (-1) 0 0 ∧
      p ≠ anchor read + pos (-1) 0 1 := by
  rw [List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    refine ⟨?_,?_,?_⟩
    all_goals intro h; subst p; cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    refine ⟨?_,?_,?_⟩
    all_goals intro h; rw [h] at slab; cases read
    all_goals norm_num [anchor,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at slab

theorem untouched_neighbour (side : Fin 4) (read write : Bool)
    (r : Row) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨⟨cls,selectors⟩,hface,hval⟩ := Option.map_eq_some_iff.mp hf
  have heq : cls = l.1 := congrArg Prod.fst hval
  have unmoved : ¬ movedClass l.1 := heq ▸
    untouched_no_moved side read write x hx e cls selectors hface
  have hp := untouched_positions side read write x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have hn : nbr x.1 e ≠ anchor read + pos (-1) 0 0 := by
    intro hit
    rcases removed_neighbours side read write x.1 e
        (List.mem_map.mpr ⟨x,hxall,rfl⟩) hit with ⟨ha,_⟩ | ⟨hc,_⟩
    · exact hp.1 ha
    · exact hp.2.2 hc
  simp only [cellMap,if_neg hn,if_neg hp.2.1,faceFor,if_neg unmoved]

theorem store_neighbour (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest)
    (x : Slot) (hx : x ∈ [a,b,c]) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [Data.tile,Kind.face,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [cellMap,anchor,faceFor,movedClass,swapFace,nbr,Position.translate,
    Direction.step,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,AxisSign.coefficient,
    pos,funext_iff,Fin.forall_fin_succ,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every original source face commutes with the spatial surgery and its
label-directed face motion. External targets are covered by this equality;
no global injectivity of the spatial map is assumed. -/
theorem neighbour_transport (side : Fin 4) (read write : Bool) (r : Row)
    (x : Slot) (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨a,b,c,rest,hd,_,_⟩ := actual_slots side read write
  have ho : (Tile.Construction.Family.Select.oddData side).slots read write =
      ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        read write)]
    rw [hd]
  have hr : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  rw [ho,List.mem_append] at hx
  rcases hx with hx | hx
  · exact untouched_neighbour side read write r x (List.mem_append.mpr (Or.inl hx)) e l hf
  · simp only [List.mem_cons] at hx
    rcases hx with ha | hb | hc | ht
    · exact store_neighbour side read write r a b c rest hd x (by simp [ha]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hb]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hc]) e l hf
    · exact untouched_neighbour side read write r x
        (List.mem_append.mpr (Or.inr (hr.symm ▸ ht))) e l hf

theorem tileMap_spec (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    tileMap side u ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock ∧
      TileTransport u (tileMap side u) := by
  simp only [tileMap,dif_pos hu]
  exact Classical.choose_spec (stock_image side u hu)

theorem tileMap_eq (side : Fin 4) (u v : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (ht : TileTransport u v) :
    tileMap side u = v := (tileMap_spec side u hu).2.unique ht

/-- Untouched source slots retain their complete positioned tile. -/
theorem map_untouched (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11) :
    mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
      (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  have hp := untouched_positions side r.b r.bp x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hall : x ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have ht : TileTransport ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x hx e cls selectors hf
  have hm := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      x hall) ht
  simp only [mapMove,cellMap,if_neg hp.2.1,hm]

/-- The three moved slots use their original row and exact new positions. -/
theorem map_store (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 8 = a :: b :: c ::
        rest) :
    mapMove side r.b (a.1,(Tile.Construction.Family.Select.oddData side).tile a.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.saSlot a).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.saSlot a).2.1 r) ∧
    mapMove side r.b (b.1,(Tile.Construction.Family.Select.oddData side).tile b.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.elbowSlot a b).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.elbowSlot a b).2.1 r) ∧
    mapMove side r.b (c.1,(Tile.Construction.Family.Select.oddData side).tile c.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.sbSlot b c).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.sbSlot b c).2.1 r) := by
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  have ta := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      a ha) ht.1
  have tb := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      b hb) ht.2.1
  have tc := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      c hc) ht.2.2
  simp only [mapMove,Tile.Construction.Select.OddElbowSource.saSlot,
      Tile.Construction.Select.OddElbowSource.elbowSlot,
    Tile.Construction.Select.OddElbowSource.sbSlot,ta,tb,tc,Prod.mk.injEq,and_true]
  rw [source_slots] at hd
  cases hread : r.b <;> cases hwrite : r.bp
  all_goals rw [hread,hwrite] at hd
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp [cellMap,anchor,hread,pos,funext_iff,Fin.forall_fin_succ]

/-- Spatial and full-tile transport gives exactly the installed elbowed
station, preserving its original ordering and arbitrary row states. -/
theorem map_station (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station
        (Tile.Construction.Family.Select.oddData side) r).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData side).elbow r := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have ho : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        r.b r.bp)]
    rw [hd]
  have hs : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have hp : ∀ x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inl hx))
  have htail : ∀ x ∈ rest,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inr (hs.symm ▸ hx)))
  have hstore := map_store side r hr a b c rest hd
  unfold Tile.Construction.Head.EvenCbpRegistration.station
  rw [hn]
  conv_lhs => rw [ho]
  simp only [List.map_append,List.map_cons,List.map_map,
      Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
    Function.comp_def]
  rw [List.map_congr_left hp,List.map_congr_left htail,hstore.1,hstore.2.1,hstore.2.2]

end Elbow

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

open Tile.Construction.Head.EvenCbpRegistration (station route)

end

end Tile.Construction.Odd.CbpRegistration



end

-- source: Tile.Construction.Orientation.Oddsel
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

theorem tileMap_spec (k : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData k).stock) :
    tileMap k u ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock ∧
      TileTransport u (tileMap k u) := by
  simp only [tileMap, dif_pos hu]
  exact Classical.choose_spec (stock_image k u hu)

theorem map_station (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station (Tile.Construction.Family.Select.oddData k)
        r).map (mapMove k r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData k).elbow r :=
  Tile.Construction.Odd.CbpRegistration.Elbow.map_station k r hr

theorem map_at (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (i : Nat) (x y : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp)[i]? = some x)
    (hy : ((Tile.Construction.Family.Select.oddData k).elbow.slots r.b r.bp)[i]? = some y) :
    mapMove k r.b (x.1, (Tile.Construction.Family.Select.oddData k).tile x.2.1 r) =
      (y.1, (Tile.Construction.Family.Select.oddData k).elbow.tile y.2.1 r) := by
  have h := congrArg (fun l => l[i]?) (map_station k r hr)
  simp only [Tile.Construction.Head.EvenCbpRegistration.station, List.getElem?_map,
    hx, hy, Option.map_some] at h
  exact Option.some.inj h

theorem mapOcc_position {k : Fin 4} (o : OldOccurrence k) :
    cellMap o.row.b o.slot.1 = (mapOcc o).slot.1 := by
  have h := map_at k o.row o.row_mem o.index o.slot (mapOcc o).slot
    o.slot_at (mapOcc o).slot_at
  exact congrArg Prod.fst h

theorem mapOcc_tile {k : Fin 4} (o : OldOccurrence k) :
    tileMap k o.sourceTile = (mapOcc o).sourceTile := by
  have h := map_at k o.row o.row_mem o.index o.slot (mapOcc o).slot
    o.slot_at (mapOcc o).slot_at
  exact congrArg Prod.snd h

theorem mapOcc_transport {k : Fin 4} (o : OldOccurrence k) :
    TileTransport o.sourceTile (mapOcc o).sourceTile := by
  rw [← mapOcc_tile o]
  exact (tileMap_spec k o.sourceTile o.source_mem).2

theorem chain_pair (l : List Slot) (hc : KChain l)
    (j : Nat) (x y : Slot) (hx : l[j]? = some x) (hy : l[j + 1]? = some y) :
    KLink x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hylt, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := kchain_get l hc j hylt
  simpa only [hxeq, hyeq] using hh

theorem preceding_link {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : KLink o.previous o.slot := by
  have hnext : (D.slots o.row.b o.row.bp)[o.index - 1 + 1]? = some o.slot := by
    have heq : o.index - 1 + 1 = o.index := by omega
    simpa only [heq] using o.slot_at
  exact chain_pair _ (G.chain o.row.b o.row.bp)
    (o.index - 1) o.previous o.slot (o.previous_at hi) hnext

theorem pred_neighbour {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : nbr o.slot.1 o.sourcePred = o.previous.1 := by
  obtain ⟨e, he, F, _, _⟩ := preceding_link G o hi
  have hd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
    o.previous.1 o.slot.1 e he
  have hp : o.sourcePred = e.opposite := by
    simp only [Occurrence.sourcePred, if_neg hi, hd]
  rw [hp, ← he]
  exact nbr_nbr_opposite o.previous.1 e

theorem input_zero {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index = 0) :
    o.sourceTile o.sourcePred = some (D.launchClass, [o.row.s]) := by
  obtain ⟨x, hx, _, hf⟩ := G.head o.row.b o.row.bp
  have ho : (D.slots o.row.b o.row.bp).head? = some o.slot := by
    rw [List.head?_eq_getElem?]
    simpa only [hi] using o.slot_at
  have hxs : x = o.slot := Option.some.inj (hx.symm.trans ho)
  subst x
  rw [o.sourcePred_zero hi]
  change (o.slot.2.1.face zm).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf o.row))) = _
  rw [hf]
  rfl

theorem input_exists {D : Data} (G : Good D) (o : Occurrence D) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l := by
  by_cases hi : o.index = 0
  · exact ⟨_, input_zero G o hi⟩
  · obtain ⟨e, he, F, _, hf⟩ := preceding_link G o hi
    have hd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      o.previous.1 o.slot.1 e he
    have hp : o.sourcePred = e.opposite := by
      simp only [Occurrence.sourcePred, if_neg hi, hd]
    refine ⟨(F.1, F.2.map (evalSel D.keyOf o.row)), ?_⟩
    rw [hp]
    change (o.slot.2.1.face e.opposite).map _ = _
    rw [hf]
    rfl

theorem old_good (k : Fin 4) : Good (Tile.Construction.Family.Select.oddData k) :=
  good_of_wf (odd_wf k)

theorem new_good (k : Fin 4) : Good (Tile.Construction.Family.Select.oddData k).elbow :=
  good_elbow (odd_wf k)

theorem old_launch (k : Fin 4) : (Tile.Construction.Family.Select.oddData k).launchClass = 5 := by
  fin_cases k <;> rfl

theorem mapOcc_pred {k : Fin 4} (o : OldOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    (mapOcc o).sourcePred = faceFor l o.sourcePred := by
  by_cases hi : o.index = 0
  · have heq : l = ((Tile.Construction.Family.Select.oddData k).launchClass, [o.row.s]) :=
      Option.some.inj (hl.symm.trans (input_zero (old_good k) o hi))
    have hi' : (mapOcc o).index = 0 := hi
    rw [(mapOcc o).sourcePred_zero hi', o.sourcePred_zero hi, heq, old_launch]
    simp [faceFor, movedClass]
  · have hi' : (mapOcc o).index ≠ 0 := hi
    have hp := map_at k o.row o.row_mem (o.index - 1)
      o.previous (mapOcc o).previous (o.previous_at hi) ((mapOcc o).previous_at hi')
    have hprevious : cellMap o.row.b o.previous.1 = (mapOcc o).previous.1 :=
      congrArg Prod.fst hp
    have natural := neighbour_transport k o.row.b o.row.bp o.row o.slot o.slot_mem
      o.sourcePred l hl
    rw [pred_neighbour (old_good k) o hi, hprevious, mapOcc_position o] at natural
    have hleft := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      (mapOcc o).slot.1 (mapOcc o).previous.1 (mapOcc o).sourcePred
      (pred_neighbour (new_good k) (mapOcc o) hi')
    have hright := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      (mapOcc o).slot.1 (mapOcc o).previous.1 (faceFor l o.sourcePred) natural.symm
    exact hleft.symm.trans hright

theorem occurrence_ext {D : Data} (a b : Occurrence D)
    (hr : a.row = b.row) (hi : a.index = b.index) (hx : a.slot = b.slot) : a = b := by
  cases a
  cases b
  cases hr
  cases hi
  cases hx
  rfl

theorem mapOcc_unmapOcc {k : Fin 4} (o : OddOccurrence k) :
    mapOcc (unmapOcc o) = o := by
  refine occurrence_ext _ _ rfl rfl ?_
  have ha := (List.getElem?_eq_some_iff.mp (mapOcc (unmapOcc o)).slot_at).2
  have hb := (List.getElem?_eq_some_iff.mp o.slot_at).2
  exact ha.symm.trans hb

theorem mapOcc_surjective (k : Fin 4) : Function.Surjective (@mapOcc k) :=
  fun o => ⟨unmapOcc o, mapOcc_unmapOcc o⟩

end Transport

namespace OddOccurrence

variable {k : Fin 4}

theorem input_face (o : OddOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l =>
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold tile pred renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Labels.SelExhaustion.σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_of_source (o : OddOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  rw [o.input_face, hl]
  rfl

theorem source_input_exists (o : OddOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Transport.input_exists (Transport.new_good k) o

theorem input_exists (o : OddOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  exact ⟨_, o.input_of_source l hl⟩

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

theorem face_mem (κ : Kind) (d : Direction 3)
    (hd : κ.face d ≠ none) : d ∈ occupiedFaces κ := by
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases d with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · cases hf : κ.face d with
    | none => exact False.elim (hd hf)
    | some f => rfl

theorem mem_pair {α : Type*} (xs : List α) (i o e : α)
    (hlen : xs.length ≤ 2) (hi : i ∈ xs) (ho : o ∈ xs)
    (hne : i ≠ o) (he : e ∈ xs) : e = i ∨ e = o := by
  cases xs with
  | nil => cases hi
  | cons a xs =>
    cases xs with
    | nil =>
      have hia : i = a := by simpa only [List.mem_singleton] using hi
      have hoa : o = a := by simpa only [List.mem_singleton] using ho
      exact False.elim (hne (hia.trans hoa.symm))
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ho he
        rcases hi with rfl | rfl <;> rcases ho with rfl | rfl
        · exact False.elim (hne rfl)
        · exact he
        · exact he.elim Or.inr Or.inl
        · exact False.elim (hne rfl)
      | cons c xs =>
        simp only [List.length_cons] at hlen
        omega

theorem source_degree (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write) :
    (occupiedFaces x.2.1).length ≤ 2 ∨ x = readerSlot ∨ x = forkSlot := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots] at hx
  cases read <;> cases write
  all_goals
    simp only [BF0o.slots, BF0o.slots00, BF0o.slots01, BF0o.slots10,
      BF0o.slots11, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals first
    | exact Or.inl (by change 2 ≤ 2; exact Nat.le_refl 2)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

theorem old_ordinary_support (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (hr : x ≠ readerSlot) (hf : x ≠ forkSlot)
    (i o e : Direction 3) (hio : i ≠ o)
    (hi : x.2.1.face i ≠ none) (ho : x.2.1.face o ≠ none)
    (he : x.2.1.face e ≠ none) : e = i ∨ e = o := by
  rcases source_degree side read write x hx with htwo | hreader | hfork
  · exact mem_pair (occupiedFaces x.2.1) i o e htwo
      (face_mem _ _ hi) (face_mem _ _ ho) hio (face_mem _ _ he)
  · exact False.elim (hr hreader)
  · exact False.elim (hf hfork)

theorem reader_support (e : Direction 3)
    (he : readerSlot.2.1.face e ≠ none) : e = xm ∨ e = ym ∨ e = yp := by
  rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact False.elim (he rfl)

theorem fork_support (e : Direction 3)
    (he : forkSlot.2.1.face e ≠ none) : e = xm ∨ e = yp ∨ e = zp := by
  rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact False.elim (he rfl)

theorem reader_at (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).slots read write)[4]? = some readerSlot := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem reader_previous (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).slots read write)[3]? =
      some (pos 1 1 0, BF0o.k3, Mode.plain) := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem fork_last (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).slots read write).getLast? = some forkSlot := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

theorem fork_at (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).slots read write)[
      ((Tile.Construction.Family.Select.oddData side).slots read write).length - 1]? =
        some forkSlot := by
  simpa only [List.getLast?_eq_getElem?] using fork_last side read write

theorem old_positions_nodup (side : Fin 4) (read write : Bool) :
    (((Tile.Construction.Family.Select.oddData side).slots read write).map Prod.fst).Nodup :=
  (List.nodup_append.mp
    ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).nodup read write false)).1

theorem old_index_eq_of_position (side : Fin 4) (read write : Bool)
    (i j : Nat) (x y : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).slots read write)[i]? = some x)
    (hy : ((Tile.Construction.Family.Select.oddData side).slots read write)[j]? = some y)
    (hpos : x.1 = y.1) : i = j := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  have hj := (List.getElem?_eq_some_iff.mp hy).1
  have ex := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
  have ey := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hy)
  apply (List.Nodup.getElem_inj_iff (old_positions_nodup side read write)
    (hi := by simpa only [List.length_map] using hi)
    (hj := by simpa only [List.length_map] using hj)).mp
  simpa only [List.getElem_map, ex, ey] using hpos

theorem reader_index (side : Fin 4) (read write : Bool) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).slots read write)[j]? = some x)
    (hp : x.1 = pos 2 1 0) : j = 4 :=
  old_index_eq_of_position side read write j 4 x readerSlot
    hx (reader_at side read write) hp

theorem fork_index (side : Fin 4) (read write : Bool) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).slots read write)[j]? = some x)
    (hp : x.1 = pos 31 1 0) :
    j = ((Tile.Construction.Family.Select.oddData side).slots read write).length - 1 :=
  old_index_eq_of_position side read write j
    (((Tile.Construction.Family.Select.oddData side).slots read write).length - 1) x forkSlot
      hx (fork_at side read write) hp

theorem shape_length (side : Fin 4) (read write : Bool) :
    ((Tile.Construction.Family.Select.oddData side).slots read write).length =
      if read then 128 else 132 := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases read <;> cases write <;> rfl

end OddSupport

namespace OldReceiver

theorem system_stock (k : Fin 4) :
    (system k).tileSet = (Tile.Construction.Family.Select.oddData k).stock := by
  have hD : Tile.Construction.Family.Select.oddData k =
      (Tile.Construction.Align.Chain.oddTable k).base.data := by
    fin_cases k <;> rfl
  rw [hD]
  rfl

theorem system_foreign (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).Foreign (system k) := by
  intro v hv
  exact Or.inl ((system_stock k) ▸ hv)

theorem route_pair (D : Data) (b bp final : Bool) :
    ∀ (xs : List Slot) (occ : List (Position 3)),
      D.routeB b bp final occ xs = true →
      ∀ (j : Nat) (x y : Slot), xs[j]? = some x →
        xs[j + 1]? = some y → nextCheck D b bp x y = true := by
  intro xs
  induction xs with
  | nil => intro occ hc j x y hx hy; cases hx
  | cons a rest ih =>
      intro occ hc j x y hx hy
      cases rest with
      | nil =>
          cases j with
          | zero => simp at hy
          | succ j => simp at hx
      | cons b' rest =>
          simp only [Data.routeB, Bool.and_eq_true] at hc
          cases j with
          | zero =>
              have hax : a = x := Option.some.inj hx
              have hby : b' = y := Option.some.inj hy
              subst a
              subst b'
              exact hc.1.1.2
          | succ j =>
              exact ih (a.1 :: occ) hc.2 j x y
                (by simpa using hx) (by simpa using hy)

theorem before_choice_at (k : Fin 4) (b bp : Bool) :
    ((Tile.Construction.Family.Select.oddData k).slots b bp)[choiceCut b - 1]? =
      some (beforeChoice b) := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

theorem choiceOccurrence_pred (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) :
    (choiceOccurrence k r hr).sourcePred = if r.b then ym else xp := by
  have hp := (choiceOccurrence k r hr).sourcePred_succ
    (choiceCut r.b - 1) (beforeChoice r.b)
    (by change choiceCut r.b = choiceCut r.b - 1 + 1
        cases r.b <;> rfl)
    (before_choice_at k r.b r.bp)
  rw [hp]
  change (routeDirection (beforeChoice r.b).1
    (choiceSlot k r.b r.bp).1).opposite = _
  have hd : routeDirection (beforeChoice r.b).1
      (choiceSlot k r.b r.bp).1 = if r.b then yp else xm := by
    cases hb : r.b
    · change routeDirection (pos 1 (-1) 0) (pos 0 (-1) 0) = xm
      exact Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ (by decide)
    · change routeDirection (pos 2 1 0) (pos 2 2 0) = yp
      exact Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ (by decide)
  rw [hd]
  cases r.b <;> rfl

theorem choice_kinds (k : Fin 4) (b bp : Bool) :
    (Tile.Construction.Family.Select.oddData k).choiceKind b bp = BF0o.choiceKind b bp := by
  fin_cases k <;> cases b <;> cases bp <;> rfl

theorem shared_choice_face (k : Fin 4) (b : Bool)
    (q : Direction 3) (F : Nat × List Sel)
    (h0 : ((Tile.Construction.Family.Select.oddData k).choiceKind b false).face q = some F)
    (h1 : ((Tile.Construction.Family.Select.oddData k).choiceKind b true).face q = some F) :
    q = if b then ym else xp := by
  rw [choice_kinds] at h0 h1
  rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases q with
      rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases b <;>
    simp_all [BF0o.choiceKind, BF0o.k8, BF0o.k9, BF0o.k191, BF0o.k192,
      Kind.face, xm, xp, ym, yp, zm, zp, Fin.ext_iff]
  all_goals
    exact absurd (h0.trans h1.symm) (by simp)

theorem option_row_mem (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (p : Bool × Nat) (hp : p ∈ (Tile.Construction.Family.Select.oddData k).opts r.s r.b) :
    (⟨r.s, r.b, p.1, p.2⟩ : Row) ∈ (Tile.Construction.Family.Select.oddData k).rows :=
  ((Tile.Construction.Family.Select.oddData k).mem_rows _).mpr
    ⟨(((Tile.Construction.Family.Select.oddData k).mem_rows r).mp hr).1, hp⟩

theorem step_receiver {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[o.index + 1]? =
        some y)
    (l : Label)
    (hs : o.sourceTile (routeDirection o.slot.1 y.1) = some l)
    (v : PTile) (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v (routeDirection o.slot.1 y.1).opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧
      (routeDirection o.slot.1 y.1).opposite = z.sourcePred := by
  let D := Tile.Construction.Family.Select.oddData k
  have hW := Tile.Construction.Passes.Cbp.StationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := route_pair D o.row.b o.row.bp false
    (D.slots o.row.b o.row.bp) (occList o.row.b false)
    (hW.routes o.row.b o.row.bp false) o.index o.slot y o.slot_at hy
  have hvin : v ∈ indexedIncoming (system k) (selIndex (system k))
      (D.tile o.slot.2.1 o.row) (routeDirection o.slot.1 y.1) :=
    (Tile.Construction.Select.Select.mem_indexedIncoming (system k) rfl _ _ l hs v).mpr
      ⟨(system_stock k).symm ▸ hv, hr⟩
  let z : OldOccurrence k := ⟨o.row, o.row_mem, o.index + 1, y, hy⟩
  have hzmem : D.tile y.2.1 o.row ∈ (system k).tileSet := by
    rw [system_stock]
    exact z.source_mem
  have hzpred : (routeDirection o.slot.1 y.1).opposite = z.sourcePred :=
    (z.sourcePred_succ o.index o.slot rfl o.slot_at).symm
  cases hm : y.2.2 with
  | plain =>
      rw [nextCheck, hm, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · have he := D.uniqueB_sound (system k) rfl (system_foreign k) hC
          (routeDirection o.slot.1 y.1) o.slot.2.1 y.2.1 hc o.row hzmem
        rw [he] at hvin
        exact ⟨z, Finset.mem_singleton.mp hvin, hzpred⟩
      · have he := D.uniqueRowB_sound (system k) rfl (system_foreign k) hC
          hW.optsFun_prop o.row.b o.row.bp (routeDirection o.slot.1 y.1)
          o.slot.2.1 y.2.1 hc o.row o.row_mem rfl rfl hzmem
        rw [he] at hvin
        exact ⟨z, Finset.mem_singleton.mp hvin, hzpred⟩
  | choice =>
      rw [nextCheck, hm] at hc
      have hmem : ∀ p ∈ D.opts o.row.s o.row.b,
          D.tile (D.choiceKind o.row.b p.1) ⟨o.row.s, o.row.b, p.1, p.2⟩ ∈
            (system k).tileSet := by
        intro p hp
        rw [system_stock]
        exact (choiceOccurrence k _ (option_row_mem k o.row o.row_mem p hp)).source_mem
      have he := D.choiceB_sound (system k) rfl (system_foreign k) hC
        o.row.b (routeDirection o.slot.1 y.1) o.slot.2.1 hc o.row o.row_mem hmem
      rw [he] at hvin
      simp only [Data.choiceTiles, List.mem_toFinset, List.mem_map] at hvin
      obtain ⟨p, hp, hpv⟩ := hvin
      let r' : Row := ⟨o.row.s, o.row.b, p.1, p.2⟩
      have hr' : r' ∈ D.rows := option_row_mem k o.row o.row_mem p hp
      let z' := choiceOccurrence k r' hr'
      obtain ⟨F0, hF0, h0⟩ := Tile.Construction.Passes.Cbp.StationLinks.choiceB_face D hc false
      obtain ⟨F1, hF1, h1⟩ := Tile.Construction.Passes.Cbp.StationLinks.choiceB_face D hc true
      have hF : F0 = F1 := Option.some.inj (hF0.symm.trans hF1)
      rw [← hF] at h1
      have hd := shared_choice_face k o.row.b
        (routeDirection o.slot.1 y.1).opposite F0 h0 h1
      refine ⟨z', hpv.symm, ?_⟩
      exact hd.trans (choiceOccurrence_pred k r' hr').symm

end OldReceiver

namespace OldReceiver

theorem fork_checks {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) :
    (Tile.Construction.Family.Select.oddData k).exitLUB o.slot.2.1 = true ∧
      (Tile.Construction.Family.Select.oddData k).exitHeadB o.slot.2.1 = true := by
  obtain ⟨x, hx, _, hL, hH⟩ := Tile.Construction.Passes.Cbp.StationLinks.wf_exits
    (Tile.Construction.Passes.Cbp.StationLinks.odd_wf k) o.row.b o.row.bp
  have hxF : x = OddSupport.forkSlot :=
    Option.some.inj (hx.symm.trans (OddSupport.fork_last k o.row.b o.row.bp))
  have hxO : x = o.slot := hxF.trans hfork.symm
  simpa only [hxO] using And.intro hL hH

theorem fork_zp_receiver {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) (l : Label)
    (hs : o.sourceTile zp = some l) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v zp.opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧ zp.opposite = z.sourcePred := by
  let D := Tile.Construction.Family.Select.oddData k
  have hW := Tile.Construction.Passes.Cbp.StationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := (fork_checks o hfork).1
  unfold Data.exitLUB at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨⟨hf, hclass⟩, hsites⟩, hextra⟩, _⟩, _⟩ := hc
  have hu : o.sourceTile zp = some (D.launchClass, [o.row.t]) := by
    change D.tile o.slot.2.1 o.row zp = _
    rw [Data.tile_apply, hf] <;> rfl
  have hl : l = (D.launchClass, [o.row.t]) := Option.some.inj (hs.symm.trans hu)
  have hvo : v zm = some (D.launchClass, [o.row.t]) := by
    change v zm = some l at hr
    simpa only [hl] using hr
  have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  rcases D.fibre_cases (system k) (system_foreign k) hC v
      ((system_stock k).symm ▸ hv) zm D.launchClass [o.row.t] hvo hclass hnl with
    ⟨r', hr', x, hx, hvEq, hsite, A', hA', hvals⟩ | ⟨_, hdir⟩
  · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
    have hhead := hW.head r'.b r'.bp
    rw [List.head?_eq_getElem?] at hhead
    let z : OldOccurrence k :=
      ⟨r', hr', 0, (pos (-1) 1 1, D.luKind, Mode.plain), hhead⟩
    refine ⟨z, ?_, (z.sourcePred_zero rfl).symm⟩
    exact hvEq.trans (congrArg (fun κ => D.tile κ r') hk)
  · exact (hextra hdir).elim

theorem fork_yp_receiver {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) (l : Label)
    (hs : o.sourceTile yp = some l) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v yp.opposite = some l) :
    v ∈ (Tile.Construction.Family.Select.oddData k).extras ∧ yp.opposite = ym ∧ v ym ≠ none := by
  let D := Tile.Construction.Family.Select.oddData k
  have hW := Tile.Construction.Passes.Cbp.StationLinks.odd_wf k
  have hC := D.complete_of_completeB hW.complete
  have hc := (fork_checks o hfork).2
  unfold Data.exitHeadB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨hf, hclass⟩, hsites⟩, _⟩ := hc
  have hu : o.sourceTile yp = some (D.resetClass, [D.keyOf o.row.t]) := by
    change D.tile o.slot.2.1 o.row yp = _
    rw [Data.tile_apply, hf] <;> rfl
  have hl : l = (D.resetClass, [D.keyOf o.row.t]) :=
    Option.some.inj (hs.symm.trans hu)
  have hvo : v ym = some (D.resetClass, [D.keyOf o.row.t]) := by
    change v ym = some l at hr
    simpa only [hl] using hr
  have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  rcases D.fibre_cases (system k) (system_foreign k) hC v
      ((system_stock k).symm ▸ hv) ym D.resetClass [D.keyOf o.row.t]
      hvo hclass hnl with
    ⟨r', hr', x, hx, hvEq, hsite, A', hA', hvals⟩ | ⟨hextra, hdir⟩
  · exact ((hsites _ hsite) rfl).elim
  · refine ⟨hextra, rfl, ?_⟩
    rw [hvo]
    exact Option.some_ne_none _

end OldReceiver

namespace OldReceiver

/-- Evaluating a symbolic face cannot create a face from a blank. -/
theorem symbolic_nonblank {D : Data} {κ : Kind} {r : Row}
    {d : Direction 3} {l : Label} (h : D.tile κ r d = some l) :
    κ.face d ≠ none := by
  intro hf
  rw [Data.tile_apply, hf] at h
  cases h

/-- The unchanged initial pair is shared by all four original shapes. -/
theorem first_pair (k : Fin 4) (b bp : Bool) :
    ((Tile.Construction.Family.Select.oddData k).slots b bp)[0]? =
      some (pos (-1) 1 1, BF0o.k0, Mode.plain) ∧
    ((Tile.Construction.Family.Select.oddData k).slots b bp)[1]? =
      some (pos 0 1 1, BF0o.k1, Mode.plain) := by
  simp only [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases b <;> cases bp <;> exact ⟨rfl, rfl⟩

theorem next_link {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y) :
    Tile.Construction.Passes.Cbp.StationLinks.KLink o.slot y := by
  have hyl := (List.getElem?_eq_some_iff.mp hy).1
  have hlink := Tile.Construction.Passes.Cbp.StationLinks.kchain_get
    ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)
    ((Transport.old_good k).chain o.row.b o.row.bp) o.index hyl
  have hx := Option.some.inj
    ((List.getElem?_eq_getElem o.index_lt).symm.trans o.slot_at)
  have hy' := Option.some.inj
    ((List.getElem?_eq_getElem hyl).symm.trans hy)
  simpa only [hx, hy'] using hlink

/-- An outgoing path edge cannot be the designated incoming edge. -/
theorem next_ne_input {k : Fin 4} (o : OldOccurrence k) (y : Slot)
    (hy : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y)
    (q : Direction 3) (hq : nbr o.slot.1 q = y.1) :
    o.sourcePred ≠ q := by
  intro heq
  by_cases hi : o.index = 0
  · obtain ⟨hx0, hy1⟩ := first_pair k o.row.b o.row.bp
    have ho0 : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[0]? =
        some o.slot := by
      simpa only [hi] using o.slot_at
    have hy1' : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[1]? =
        some y := by
      simpa only [hi, Nat.zero_add] using hy
    have hox : o.slot = (pos (-1) 1 1, BF0o.k0, Mode.plain) :=
      Option.some.inj (ho0.symm.trans hx0)
    have hyy : y = (pos 0 1 1, BF0o.k1, Mode.plain) :=
      Option.some.inj (hy1'.symm.trans hy1)
    rw [← heq, o.sourcePred_zero hi, hox, hyy] at hq
    have hx := congrFun hq 0
    simp [nbr, Position.translate, Direction.step, zm, pos,
      AxisSign.coefficient] at hx
  · have hp := Transport.pred_neighbour (Transport.old_good k) o hi
    have hxy : o.previous.1 = y.1 := by
      rw [← hp, heq]
      exact hq
    have hj := OddSupport.old_index_eq_of_position k o.row.b o.row.bp
      (o.index - 1) (o.index + 1) o.previous y
      (o.previous_at hi) hy hxy
    omega

theorem ordinary_receiver {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot ≠ OddSupport.readerSlot)
    (hfork : o.slot ≠ OddSupport.forkSlot)
    (d : Direction 3) (l : Label)
    (hs : o.sourceTile d = some l) (hd : d ≠ o.sourcePred)
    (v : PTile) (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v d.opposite = some l) :
    ∃ z : OldOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred := by
  have hn : o.index + 1 <
      ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp).length := by
    by_contra hn
    have hj : o.index =
        ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp).length - 1 := by
      have := o.index_lt
      omega
    apply hfork
    have hat : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[
        o.index]? = some OddSupport.forkSlot := by
      rw [hj]
      exact OddSupport.fork_at k o.row.b o.row.bp
    exact Option.some.inj (o.slot_at.symm.trans hat)
  let y : Slot := ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[o.index +
      1]'hn
  have hy : ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp)[
      o.index + 1]? = some y :=
    List.getElem?_eq_getElem hn
  obtain ⟨q, hq, F, hF, _⟩ := next_link o y hy
  have heq : routeDirection o.slot.1 y.1 = q :=
    Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ q hq
  have hio := next_ne_input o y hy q hq
  obtain ⟨li, hli⟩ := Transport.input_exists (Transport.old_good k) o
  have hsi : o.slot.2.1.face o.sourcePred ≠ none := symbolic_nonblank hli
  have hso : o.slot.2.1.face q ≠ none := by
    rw [hF]
    intro h
    cases h
  have hsd : o.slot.2.1.face d ≠ none := symbolic_nonblank hs
  rcases OddSupport.old_ordinary_support k o.row.b o.row.bp o.slot
      o.slot_mem hreader hfork o.sourcePred q d hio hsi hso hsd with hdi | hdq
  · exact False.elim (hd hdi)
  · have hdir : d = routeDirection o.slot.1 y.1 := hdq.trans heq.symm
    rw [hdir] at hs hr ⊢
    exact step_receiver o y hy l hs v hv hr

theorem reader_input {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot = OddSupport.readerSlot) :
    o.sourcePred = xm := by
  have hi : o.index = 4 := OddSupport.reader_index k o.row.b o.row.bp
    o.index o.slot o.slot_at (by rw [hreader]; rfl)
  have hp := o.sourcePred_succ 3 (pos 1 1 0, BF0o.k3, Mode.plain)
    (by omega) (OddSupport.reader_previous k o.row.b o.row.bp)
  rw [hreader] at hp
  change o.sourcePred = (routeDirection (pos 1 1 0) (pos 2 1 0)).opposite at hp
  have hq : routeDirection (pos 1 1 0) (pos 2 1 0) = xp := by
    apply Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ xp
    funext a
    fin_cases a <;>
      simp [nbr, Position.translate, Direction.step, xp, pos,
        AxisSign.coefficient, Pi.single_apply]
  rw [hq] at hp
  exact hp

/-- The shape never reaches `(31,y,0)` with `y > 1` nor `(31,1,z)` with `z > 0`. -/
theorem geomB_hi {p : Position 3}
    (h : Tile.Construction.Select.Select.Data.geomB p = true) (h0 : p 0 = 31) :
    p = pos 31 1 0 ∨ 6 ≤ p 2 := by
  simp only [Tile.Construction.Select.Select.Data.geomB, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h.2 with (h1 | h2) | h3
  · exact absurd h0 h1
  · exact Or.inl h2
  · exact Or.inr h3

theorem not_geom_pos (p : Position 3)
    (h : Tile.Construction.Select.Select.Data.geomB p = true) (h0 : p 0 = 31)
    (hne : p ≠ pos 31 1 0) (h2 : p 2 < 6) : False := by
  rcases geomB_hi h h0 with heq | h6
  · exact hne heq
  · omega

/-- The fork slot only ever draws from `xm`: no walk step enters `(31,1,0)`
from the two positions the checked shape leaves vacant beside it. -/
theorem fork_input {k : Fin 4} (o : OldOccurrence k)
    (hfork : o.slot = OddSupport.forkSlot) :
    o.sourcePred = xm := by
  have hn : 2 ≤ ((Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp).length := by
    rw [OddSupport.shape_length]
    split <;> omega
  have hi : o.index ≠ 0 := by
    have hpos := o.index_lt
    have hlast := OddSupport.fork_index k o.row.b o.row.bp o.index o.slot
      o.slot_at (by rw [hfork]; rfl)
    omega
  obtain ⟨q, hq, F, -, hforkface⟩ :=
    Transport.preceding_link (Transport.old_good k) o hi
  have hprevpos : o.previous.1 = nbr o.slot.1 q.opposite :=
    (nbr_eq_iff o.previous.1 o.slot.1 q).mp hq
  have hinj : o.sourcePred = q.opposite := by
    have h1 : nbr o.slot.1 o.sourcePred = nbr o.slot.1 q.opposite := by
      rw [Transport.pred_neighbour (Transport.old_good k) o hi, hprevpos]
    apply Direction.step_injective
    funext axis
    have h := congrFun h1 axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hmem : o.previous ∈ (Tile.Construction.Family.Select.oddData k).slots o.row.b o.row.bp := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (o.previous_at hi)
    rw [← heq]
    exact List.getElem_mem hlt
  have hgeom : Tile.Construction.Select.Select.Data.geomB o.previous.1 = true :=
    List.all_eq_true.mp
      ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf k).geometry o.row.b o.row.bp) o.previous
          hmem
  rw [hfork] at hforkface
  change BF0o.k132.face q.opposite = some F at hforkface
  have hxp : BF0o.k132.face xp = none := by
    rw [Tile.Construction.Passes.Cbp.StationLinks.face_xp]; rfl
  have hym : BF0o.k132.face ym = none := by
    rw [Tile.Construction.Passes.Cbp.StationLinks.face_ym]; rfl
  have hzm : BF0o.k132.face zm = none := by
    rw [Tile.Construction.Passes.Cbp.StationLinks.face_zm]; rfl
  rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases q.opposite with h | h | h | h | h | h
  · rw [hinj, h]
  · rw [h, hxp] at hforkface
    cases hforkface
  · rw [h, hym] at hforkface
    cases hforkface
  · -- a predecessor at `(31,2,0)` is outside the checked shape
    have hpp : o.previous.1 = pos 31 2 0 := by
      rw [hprevpos, h, hfork]
      funext i
      fin_cases i <;>
        simp [OddSupport.forkSlot, nbr, Position.translate, Direction.step, yp, pos,
          AxisSign.coefficient]
    exact (not_geom_pos _ hgeom (by rw [hpp]; norm_num [pos]) (by
      rw [hpp]
      intro hh
      have h1 := congrFun hh 1
      simp only [pos] at h1
      norm_num at h1) (by rw [hpp]; norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])).elim
  · rw [h, hzm] at hforkface
    cases hforkface
  · -- a predecessor at `(31,1,1)` is outside the checked shape
    have hpp : o.previous.1 = pos 31 1 1 := by
      rw [hprevpos, h, hfork]
      funext i
      fin_cases i <;>
        simp [OddSupport.forkSlot, nbr, Position.translate, Direction.step, zp, pos,
          AxisSign.coefficient]
    exact (not_geom_pos _ hgeom (by rw [hpp]; norm_num [pos]) (by
      rw [hpp]
      intro hh
      have h2 := congrFun hh 2
      simp only [pos] at h2
      norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2) (by rw [hpp]; norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])).elim

/-- Both reader branches occur in the original read shapes. -/
theorem reader_next (k : Fin 4) (b bp : Bool) :
    ∃ y : Slot, ((Tile.Construction.Family.Select.oddData k).slots b bp)[5]? = some y ∧
      nbr OddSupport.readerSlot.1 (if b then yp else ym) = y.1 := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots]
  cases b <;> cases bp
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals
    funext a
    fin_cases a <;>
      simp [OddSupport.readerSlot, nbr, Position.translate, Direction.step,
        ym, yp, pos, AxisSign.coefficient, Pi.single_apply]

/-- Re-row the reader, whose labels depend only on the source state. -/
theorem reader_receiver {k : Fin 4} (o : OldOccurrence k)
    (hreader : o.slot = OddSupport.readerSlot)
    (b : Bool) (l : Label)
    (hs : o.sourceTile (if b then yp else ym) = some l)
    (v : PTile) (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v (if b then yp else ym).opposite = some l) :
    ∃ z : OldOccurrence k,
      v = z.sourceTile ∧ (if b then yp else ym).opposite = z.sourcePred := by
  let r : Row := (Tile.Construction.Family.Select.oddData k).rowOf o.row.s b false
  have hrmem : r ∈ (Tile.Construction.Family.Select.oddData k).rows :=
    (Tile.Construction.Passes.Cbp.StationLinks.odd_wf k).rowOf_mem o.row.s o.state.isLt b false
  let o' : OldOccurrence k :=
    { row := r
      row_mem := hrmem
      index := 4
      slot := OddSupport.readerSlot
      slot_at := OddSupport.reader_at k r.b r.bp }
  have htile : o'.sourceTile = o.sourceTile := by
    change (Tile.Construction.Family.Select.oddData k).tile OddSupport.readerSlot.2.1 r =
      (Tile.Construction.Family.Select.oddData k).tile o.slot.2.1 o.row
    rw [hreader]
    exact (Tile.Construction.Family.Select.oddData k).closedB_sound BF0o.k4 [Sel.s]
      rfl o.row r rfl
  have hb : r.b = b := rfl
  obtain ⟨y, hy, hnext⟩ := reader_next k r.b r.bp
  have hy' : ((Tile.Construction.Family.Select.oddData k).slots o'.row.b o'.row.bp)[
      o'.index + 1]? = some y := hy
  have hdir : routeDirection o'.slot.1 y.1 = (if b then yp else ym) := by
    apply Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      _ _ (if b then yp else ym)
    simpa only [hb] using hnext
  have hs' : o'.sourceTile (routeDirection o'.slot.1 y.1) = some l := by
    rw [hdir, htile]
    exact hs
  have hr' : v (routeDirection o'.slot.1 y.1).opposite = some l := by
    rw [hdir]
    exact hr
  obtain ⟨z, hz, hzin⟩ := step_receiver o' y hy' l hs' v hv hr'
  exact ⟨z, hz, by simpa only [hdir] using hzin⟩

/-- The original odd outgoing law retains all rows, shapes and choices. -/
theorem orientation {k : Fin 4} (o : OldOccurrence k)
    (d : Direction 3) (l : Label)
    (hs : o.sourceTile d = some l) (hd : d ≠ o.sourcePred)
    (v : PTile) (hv : v ∈ (Tile.Construction.Family.Select.oddData k).stock)
    (hr : v d.opposite = some l) :
    (∃ z : OldOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred) ∨
      (v ∈ (Tile.Construction.Family.Select.oddData k).extras ∧ d.opposite = ym ∧ v ym ≠ none) := by
  have hsym : o.slot.2.1.face d ≠ none := symbolic_nonblank hs
  by_cases hreader : o.slot = OddSupport.readerSlot
  · have hi := reader_input o hreader
    have hfaces := OddSupport.reader_support d
      (by simpa only [hreader] using hsym)
    rcases hfaces with rfl | rfl | rfl
    · exact False.elim (hd hi.symm)
    · exact Or.inl (reader_receiver o hreader false l hs v hv hr)
    · exact Or.inl (reader_receiver o hreader true l hs v hv hr)
  · by_cases hfork : o.slot = OddSupport.forkSlot
    · have hi := fork_input o hfork
      have hfaces := OddSupport.fork_support d
        (by simpa only [hfork] using hsym)
      rcases hfaces with rfl | rfl | rfl
      · exact False.elim (hd hi.symm)
      · exact Or.inr (fork_yp_receiver o hfork l hs v hv hr)
      · exact Or.inl (fork_zp_receiver o hfork l hs v hv hr)
    · exact Or.inl (ordinary_receiver o hreader hfork d l hs hd v hv hr)

end OldReceiver

theorem elbow_faceFor_ym (l : Label) :
    Tile.Construction.Odd.CbpRegistration.Elbow.faceFor l Tile.Construction.Select.Select.ym =
      Tile.Construction.Select.Select.ym := by
  unfold Tile.Construction.Odd.CbpRegistration.Elbow.faceFor
  split_ifs <;> rfl

/-- A numeric receiver of a noninput elbow face receives on its actual input. -/
theorem source_receiver_orientation {k : Fin 4} (o : OddOccurrence k)
    (d : Direction 3) (l : Label) (hs : o.sourceTile d = some l)
    (hd : d ≠ o.sourcePred) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock)
    (hr : v d.opposite = some l) :
    (∃ z : OddOccurrence k, v = z.sourceTile ∧ d.opposite = z.sourcePred) ∨
      (v ∈ (Tile.Construction.Family.Select.oddData k).elbow.extras ∧
        d.opposite = Tile.Construction.Select.Select.ym ∧ v Tile.Construction.Select.Select.ym ≠
            none) := by
  obtain ⟨a, rfl⟩ := Transport.mapOcc_surjective k o
  let oldd := Tile.Construction.Odd.CbpRegistration.Elbow.faceFor l d
  have hinv : Tile.Construction.Odd.CbpRegistration.Elbow.faceFor l oldd = d :=
    Tile.Construction.Odd.CbpRegistration.Elbow.faceFor_involutive l d
  have hsend : a.sourceTile oldd = some l :=
    (Transport.mapOcc_transport a d l).mp hs
  have hnoninput : oldd ≠ a.sourcePred := by
    intro equal
    have hinput : a.sourceTile a.sourcePred = some l := by
      simpa only [equal] using hsend
    have mapped := Transport.mapOcc_pred a l hinput
    rw [← equal, hinv] at mapped
    exact hd mapped.symm
  obtain ⟨w, hw, transport⟩ :=
    Tile.Construction.Odd.CbpRegistration.Elbow.stock_preimage k v hv
  have hrecv : w oldd.opposite = some l := by
    have h := (transport d.opposite l).mp hr
    simpa only [Tile.Construction.Odd.CbpRegistration.Elbow.faceFor_opposite] using h
  rcases OldReceiver.orientation (k := k) a oldd l hsend hnoninput w hw hrecv with
    ⟨z, hz, hinput⟩ | ⟨hextra, hinput, hblank⟩
  · subst w
    have hzin : z.sourceTile z.sourcePred = some l := by
      simpa only [hinput] using hrecv
    have mapped := Transport.mapOcc_pred z l hzin
    rw [← hinput, Tile.Construction.Odd.CbpRegistration.Elbow.faceFor_opposite, hinv] at mapped
    exact Or.inl ⟨Transport.mapOcc z,
      transport.unique (Transport.mapOcc_transport z), mapped.symm⟩
  · have hvw : v = w :=
      transport.unique (Tile.Construction.Odd.CbpRegistration.Elbow.extras_transport k w hextra)
    subst v
    have direction := congrArg (Tile.Construction.Odd.CbpRegistration.Elbow.faceFor l) hinput
    rw [Tile.Construction.Odd.CbpRegistration.Elbow.faceFor_opposite, hinv, elbow_faceFor_ym]
        at direction
    exact Or.inr ⟨hextra, direction, hblank⟩

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank source_input source_output source_support source_coverage)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

theorem rendered_face (k : Fin 4) (v : Tile.Construction.Select.Select.PTile)
    (d : Direction 3) :
    renderSelect k true v (σk k d) =
      (v d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, rendered_face, source_input] <;> rfl

theorem output_face (k : Fin 4) (key : Key) :
    tile k key (output k) = some (outputLabel k key) := by
  rw [tile, output, rendered_face, source_output, Option.map_some,
    Tile.Construction.Orientation.SelectOddExtras.output_spelling] <;> rfl

theorem support (k : Fin 4) (key : Key) (e : Direction 3)
    (hne : tile k key e ≠ none) : e = pred k ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := Equiv.apply_symm_apply perm e
  have hs : sourceHead key d ≠ none := by
    intro hblank
    apply hne
    rw [← he, tile, rendered_face, hblank] <;> rfl
  rcases source_support key d hs with hi | ho
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · exact Or.inr (he.symm.trans (congrArg (σk k) ho))

theorem receiver (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hm : u (output k).opposite = some (outputLabel k key)) :
    u = renderKeyed k ⟨true, key, .tailRest 0⟩ := by
  have hf : u (σk k Tile.Construction.Select.Select.zm) =
      some (Tile.Construction.Return.KeyedFibre.keyedLabel k true key (.tailEdge 0)) := by
    rw [output, σk_opp] at hm
    exact hm
  have h := Tile.Construction.Return.KeyedFibre.star_fibre k true key (.tailEdge 0)
    (by intro h; cases h) u hu (σk k Tile.Construction.Select.Select.zm) hf
  have hi : (Tile.Construction.Return.KeyedFibre.σ k).symm
      (σk k Tile.Construction.Select.Select.zm) = Tile.Construction.Select.Select.zm :=
    Equiv.symm_apply_apply _ _
  simp only [Tile.Construction.Return.KeyedFibre.Concl, hi] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨_, hbad⟩
  · have he : r = .tailRest 0 :=
      Tile.Construction.Orientation.SelectKeyedTail.tail_zero_role r hr
    subst r
    exact ht
  · cases hbad

theorem keyed_input (k : Fin 4) (key : Key) :
    (output k).opposite =
      Tile.Construction.Orientation.Keyed.input (.keyed k ⟨true, key, .tailRest 0⟩) := by
  change (σk k Tile.Construction.Select.Select.zp).opposite =
      σk k Tile.Construction.Select.Select.zm
  exact σk_opp k Tile.Construction.Select.Select.zp

theorem positive_contact (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tile k key)
        u e) :
    e = pred k ∨ ∃ child : Tile.Construction.Orientation.Keyed.Src,
      Tile.Construction.Orientation.Keyed.tileRaw child = u ∧
        e.opposite = Tile.Construction.Orientation.Keyed.input child := by
  obtain ⟨label, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have hn : tile k key e ≠ none := by
    rw [hs]
    exact Option.some_ne_none label
  rcases support k key e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = outputLabel k key :=
      Option.some.inj (hs.symm.trans (output_face k key))
    have ht := receiver k key u hu (by simpa only [hl] using hr)
    exact Or.inr ⟨.keyed k ⟨true, key, .tailRest 0⟩,
      ht.symm, keyed_input k key⟩

end OddHead

theorem station_contact {k : Fin 4} (o : OddOccurrence k)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw o.tile
        other e) :
    e = o.pred ∨
      (∃ z : OddOccurrence k, other = z.tile ∧ e.opposite = z.pred) ∨
      (∃ key : Tile.Construction.Family.SelectKeyedRoute.Key,
        other = OddHead.tile k key ∧ e.opposite = OddHead.pred k) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : Tile.Construction.Labels.SelExhaustion.σk k d = e := Equiv.apply_symm_apply perm e
  by_cases hd : d = o.sourcePred
  · exact Or.inl (he.symm.trans (congrArg (Tile.Construction.Labels.SelExhaustion.σk k) hd))
  obtain ⟨label, hface, hother⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  change Tile.Construction.Native.SelectClassifier.renderSelect k true o.sourceTile e =
    some label at hface
  rw [← he] at hface
  unfold Tile.Construction.Native.SelectClassifier.renderSelect at hface
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Labels.SelExhaustion.σk_symm]
      at hface
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def] at hface
  obtain ⟨l, hl, hlabel⟩ := Option.map_eq_some_iff.mp hface
  have hnot : ¬ (o.index = 0 ∧ d = zm) := by
    rintro ⟨hj, hz⟩
    exact hd (hz.trans (o.sourcePred_zero hj).symm)
  have fibre := Tile.Construction.Odd.SlotReceiver.slot_star_fibre k o.row o.row_mem
    o.index o.slot o.slot_at d l hl hnot
  have hm : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk k d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l)))) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock, ?_⟩
    simpa only [he, ← hlabel] using hother
  rw [fibre] at hm
  obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hm
  obtain ⟨hvstock, hvface⟩ := Finset.mem_filter.mp hv
  rcases source_receiver_orientation o d l hl hd v hvstock hvface with
    ⟨z, hz, hpred⟩ | ⟨hextra, hpred, hnonblank⟩
  · refine Or.inr (Or.inl ⟨z, ?_, ?_⟩)
    · exact hvEq.symm.trans (congrArg (Tile.Construction.Native.SelectClassifier.renderSelect k
        true) hz)
    · calc
        e.opposite = (Tile.Construction.Labels.SelExhaustion.σk k d).opposite :=
          congrArg Direction.opposite he.symm
        _ = Tile.Construction.Labels.SelExhaustion.σk k d.opposite :=
            Tile.Construction.Labels.SelExhaustion.σk_opp k d
        _ = z.pred := congrArg (Tile.Construction.Labels.SelExhaustion.σk k) hpred
  · obtain ⟨key, hk⟩ := Tile.Construction.Orientation.SelectOddExtras.source_coverage k v
      hextra ym hnonblank
    refine Or.inr (Or.inr ⟨key, ?_, ?_⟩)
    · exact hvEq.symm.trans (congrArg (Tile.Construction.Native.SelectClassifier.renderSelect k
        true) hk)
    · calc
        e.opposite = (Tile.Construction.Labels.SelExhaustion.σk k d).opposite :=
          congrArg Direction.opposite he.symm
        _ = Tile.Construction.Labels.SelExhaustion.σk k d.opposite :=
            Tile.Construction.Labels.SelExhaustion.σk_opp k d
        _ = OddHead.pred k := congrArg (Tile.Construction.Labels.SelExhaustion.σk k) hpred

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station _ o => Option.isSome_iff_exists.mpr o.input_exists
  | .head k key => by
      change (OddHead.tile k key (OddHead.pred k)).isSome = true
      rw [OddHead.input_face]
      rfl

theorem station_case (k : Fin 4) (o : OddOccurrence k) : Case (.station k o) := by
  intro u e hu hp
  rcases station_contact o u e hu hp with hi | ⟨z, ht, hd⟩ | ⟨key, ht, hd⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl ⟨.station k z, ht.symm, hd⟩)
  · exact Or.inr (Or.inl ⟨.head k key, ht.symm, hd⟩)

theorem head_case (k : Fin 4) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    Case (.head k key) := by
  intro u e hu hp
  rcases OddHead.positive_contact k key u e hu hp with hi | child
  · exact Or.inl hi
  · exact Or.inr (Or.inr child)

theorem case : ∀ s : Src, Case s
  | .station k o => station_case k o
  | .head k key => head_case k key

end

end Tile.Construction.Orientation.Oddsel



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem oddsel_case_proof (s : Tile.Construction.Orientation.Oddsel.Src) : SumCase (.oddsel s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Oddsel.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨c, ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.oddsel s', ht, hi⟩
  · exact Or.inr ⟨.base (.keyed c), ht, hi⟩

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (s : Tile.Construction.Orientation.Oddsel.Src),
    SumCase (.oddsel s) :=
  @Tile.Construction.Orientation.Closure.oddsel_case_proof
end
