-- Prove2me | solution 1 for Tile.Construction.Odd.SlotReceiver.slot_star_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:00:37.751571+00:00
-- url     : https://prove2.me/submissions/37ee5ee5-259b-4ac6-8ab0-8b96eab8de54

import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_f9.hex_2a.Thm_Tile_Construction_Odd_SlotReceiver_spell_reflection
import Theorems.hex_90.hex_c4.Thm_Tile_Construction_Odd_SlotReceiver_stock_valid
import Theorems.hex_f9.hex_cc.Thm_Tile_Construction_Odd_SlotReceiver_Grammar_original_lookup
import Theorems.hex_98.hex_f2.Thm_Tile_Construction_Odd_SlotReceiver_query_five
import Theorems.hex_eb.hex_d6.Thm_Tile_Construction_Odd_SlotReceiver_Grammar_Form_entry_ok
import Theorems.hex_7b.hex_89.Thm_Tile_Construction_Select_StoreSpelling_spell_bf_of_some
import Theorems.hex_98.hex_23.Thm_Tile_Construction_Odd_SlotReceiver_even_odd_spell_ne
import Theorems.hex_35.hex_7e.Thm_Tile_Construction_Odd_SlotReceiver_star_owning
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib.Data.List.Basic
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
import Mathlib.Computability.Primrec.List
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.List.Sublist
import Init.SizeOf
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Range
import Mathlib.Data.ZMod.Defs
import Init.Data.List.Zip
import Init.Data.String.Lemmas.StringOrder
import Mathlib
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Data.List.Chain
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Ext
import Init.Tactics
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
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
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Batteries.Tactic.OpenPrivate
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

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

namespace Data

variable (D : Data)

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

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

end Tile.Construction.Family.SelectKeyedRoute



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

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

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

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- Reading one entry out of a passed `allIdx` check. -/
theorem allIdx_get {α : Type} (f : Nat → α → Bool) :
    ∀ (n : Nat) (l : List α) (i : Nat) (x : α), allIdx f n l = true → l[i]? = some x →
      f (n + i) x = true
  | _, [], _, _, _, h => by simp at h
  | n, y :: ys, 0, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using hl.1
  | n, y :: ys, i + 1, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      have := allIdx_get f (n + 1) ys i x hl.2 (by simpa using h)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end Tile.Construction.Select.StoreSpelling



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

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- `Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent`, for the comma. -/
theorem comma_not_mem_toString (n : Nat) : ',' ∉ (toString n).toList := by
  intro hm
  have hd : (',').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no comma
(`Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free`). -/
theorem stateText_comma (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using comma_not_mem_toString n
  | sel | al | pa | out => decide

/-- `Tile.Construction.Passes.Delay.SpellingFields.list_separator_inj`, for characters. -/
theorem sep_inj (sep : Char) :
    ∀ (a b c d : List Char), sep ∉ a → sep ∉ c → a ++ sep :: b = c ++ sep :: d →
      a = c ∧ b = d
  | [], b, [], d, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, x :: xs, _, _, hc, h => by
      have he : sep = x := (List.cons.inj h).1
      exact False.elim (hc (by simp [he]))
  | x :: xs, _, [], _, ha, _, h => by
      have he : x = sep := (List.cons.inj h).1
      exact False.elim (ha (by simp [he]))
  | x :: xs, b, y :: ys, d, ha, hc, h => by
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      obtain ⟨hp, hs⟩ := sep_inj sep xs b ys d (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) htail
      exact ⟨by rw [hxy, hp], hs⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

/-- A row of `D` comes from an option of its source state. -/
theorem row_opt (D : Data) (r : Row) (hr : r ∈ D.rows) :
    ∃ o ∈ D.opts r.s r.b, r.t = o.2 := by
  unfold Data.rows at hr
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  obtain ⟨s, -, b, -, o, ho, rfl⟩ := hr
  exact ⟨o, ho, rfl⟩

theorem slots_BF1e : BF1e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF2e : BF2e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem slots_BF3e : BF3e.data.slots = BF.data.slots := show BF.slots = BF.slots from rfl

theorem keyTable_BF1e : BF1e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF2e : BF2e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem keyTable_BF3e : BF3e.data.keyTable = BF.data.keyTable :=
  show BF.keyTable = BF.keyTable from rfl

theorem n_BF1e : BF1e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF2e : BF2e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem n_BF3e : BF3e.data.n = BF.data.n := show 2904 = 2904 from rfl

theorem extras_BF1e : BF1e.data.extras = BF.data.extras := by
  simp only [BF1e.data, BF.data, BF1e.extras, BF.extras, BF1e.guardTile, BF.guardTile,
    BF1e.headALIGN, BF.headALIGN, BF1e.headPACE, BF.headPACE, BF1e.headFUP, BF.headFUP,
    BF1e.headbterm, BF.headbterm]

theorem extras_BF2e : BF2e.data.extras = BF.data.extras := by
  simp only [BF2e.data, BF.data, BF2e.extras, BF.extras, BF2e.guardTile, BF.guardTile,
    BF2e.headALIGN, BF.headALIGN, BF2e.headPACE, BF.headPACE, BF2e.headFUP, BF.headFUP,
    BF2e.headbterm, BF.headbterm]

theorem extras_BF3e : BF3e.data.extras = BF.data.extras := by
  simp only [BF3e.data, BF.data, BF3e.extras, BF.extras, BF3e.guardTile, BF.guardTile,
    BF3e.headALIGN, BF.headALIGN, BF3e.headPACE, BF.headPACE, BF3e.headFUP, BF.headFUP,
    BF3e.headbterm, BF.headbterm]

theorem optTable_BF1e : BF1e.data.optTable = BFSide.optTable BF.data.optTable 1 :=
  show BFSide.optTable BF.optTable 1 = BFSide.optTable BF.optTable 1 from rfl

theorem optTable_BF2e : BF2e.data.optTable = BFSide.optTable BF.data.optTable 2 :=
  show BFSide.optTable BF.optTable 2 = BFSide.optTable BF.optTable 2 from rfl

theorem optTable_BF3e : BF3e.data.optTable = BFSide.optTable BF.data.optTable 3 :=
  show BFSide.optTable BF.optTable 3 = BFSide.optTable BF.optTable 3 from rfl

/-- A row property survives an overwrite when it holds for the new row. -/
theorem optRows_all_set (p : List (Bool × ℕ) → Bool) (t : List (List (Bool × ℕ)))
    (index : ℕ) (row : List (Bool × ℕ)) (ht : t.all p = true) (hr : p row = true) :
    (t.set index row).all p = true := by
  induction t generalizing index with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ht
      cases index with
      | zero =>
          change (row :: tail).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using And.intro hr ht.2
      | succ index =>
          change (head :: tail.set index row).all p = true
          simpa only [List.all_cons, Bool.and_eq_true] using
            And.intro ht.1 (ih index ht.2)

/-- Overwrites preserve a row property that every replacement row has. -/
theorem optRows_setRows_all (p : List (Bool × ℕ) → Bool)
    (t : List (List (Bool × ℕ))) (rows : List (ℕ × List (Bool × ℕ)))
    (ht : t.all p = true) (hr : rows.all (fun row => p row.2) = true) :
    (BFSide.setRows t rows).all p = true := by
  induction rows generalizing t with
  | nil => exact ht
  | cons row rows ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hr
      change (BFSide.setRows (t.set row.1 row.2) rows).all p = true
      exact ih _ (optRows_all_set p t row.1 row.2 ht hr.1) hr.2

/-- The side-digit rewiring preserves a row property of the base table that the six
replacement rows have. -/
theorem optRows_optTable_all (p : List (Bool × ℕ) → Bool)
    (base : List (List (Bool × ℕ))) (d : ℕ) (hb : base.all p = true)
    (hzero : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (hone : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    (BFSide.optTable base d).all p = true := by
  have hzero' : (if d % 2 = 1 then BFSide.bit0Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hzero
    · rfl
  have hone' : (if d / 2 % 2 = 1 then BFSide.bit1Rows else []).all
      (fun row => p row.2) = true := by
    split
    · exact hone
    · rfl
  unfold BFSide.optTable
  exact optRows_setRows_all p _ _ (optRows_setRows_all p base _ hb hzero') hone'

/-- A row property of the `BF` option table and of the six replacement rows holds on the
side-`d` option table. -/
theorem optAll_BF1e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF1e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 1 h h0 h1

theorem optAll_BF2e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF2e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 2 h h0 h1

theorem optAll_BF3e (p : List (Bool × ℕ) → Bool) (h : BF.data.optTable.all p = true)
    (h0 : BFSide.bit0Rows.all (fun row => p row.2) = true)
    (h1 : BFSide.bit1Rows.all (fun row => p row.2) = true) :
    BF3e.data.optTable.all p = true :=
  optRows_optTable_all p BF.optTable 3 h h0 h1

end Tile.Construction.Select.ReachTable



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

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

/-- A label whose template has its arity (at most `2`) and whose values index the template's
name table is spelled. -/
theorem nativeSpell_isSome (odd : Bool) (l : Label) (ar : Nat) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t))
    (hlen : l.2.length = ar) (hle : ar ≤ 2)
    (hn : ∀ a ∈ l.2, a < (if km then keyNames else stationNames).size) :
    ∃ v, nativeSpell? odd l = some v := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at hn ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hlen hn ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    exact ⟨_, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    exact ⟨t.replace "{0}" N[a], by simp [Array.getElem?_eq_getElem ha]⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    subst hlen
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    exact ⟨(t.replace "{0}" N[a]).replace "{1}" N[b],
      by simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb]⟩
  · simp only [List.length_cons] at hlen
    omega

theorem faceOK_spec {c : ℕ} {A : List Sel} (h : faceOK c A = true) :
    ∃ ar km t, evenTemplates[c]? = some (ar, km, t) ∧ A.length = ar ∧ ar ≤ 2 ∧
      (km = true → ∀ a ∈ A, a = Sel.key) ∧ (km = false → ∀ a ∈ A, a ≠ Sel.key) := by
  unfold faceOK at h
  split at h
  · rename_i ar km t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨ar, km, t, ht, h1, h2, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      simpa using h3
    · subst hk
      simpa using h3
  · cases h

/-- **Every stock label is spelled from a template.** -/
theorem stock_valid (D : Data) (hc : stockCheck D = true) (l : Label)
    (hl : ∃ s ∈ D.stock, ∃ e, s e = some l) :
    (∃ e', evenTemplates[l.1]? = some e') ∧ ∃ v, nativeSpell? false l = some v := by
  unfold stockCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hextras⟩, hkeys⟩, hopts⟩, hn⟩ := hc
  obtain ⟨s, hs, e, hse⟩ := hl
  unfold Data.stock at hs
  rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨r, hr, hsr⟩ | hs
  · unfold Data.stationTiles at hsr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hsr
    unfold Data.tile at hse
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hse
    have hbb : (r.b, r.bp) ∈ shapes := by
      cases r.b <;> cases r.bp <;> simp [shapes]
    have h1 := hslots _ hbb x hx e (mem_directions e)
    simp only [hf] at h1
    obtain ⟨ar, km, t, ht, hlen, hle, hkm, hnkm⟩ := faceOK_spec h1
    refine ⟨⟨_, ht⟩, nativeSpell_isSome false _ ar km t (by simpa using ht)
      (by simpa using hlen) hle ?_⟩
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨o, ho, hto⟩ := Tile.Construction.Select.ReachTable.row_opt D r hr
    have hrs : r.s < D.n := by
      unfold Data.rows at hr
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      obtain ⟨s', hs', b', -, o', -, rfl⟩ := hr
      exact hs'
    have hrt : r.t < 2904 := by
      rw [hto]
      unfold Data.opts at ho
      rw [List.getD_eq_getElem?_getD] at ho
      cases hget : D.optTable[2 * r.s + r.b.toNat]? with
      | none => rw [hget] at ho; simp at ho
      | some os =>
        rw [hget] at ho
        exact hopts os (List.mem_of_getElem? hget) o ho
    cases km
    · have hne := hnkm rfl sl hsl
      simp only [Bool.false_eq_true, ↓reduceIte, stationNames_size]
      cases sl with
      | s => simp only [evalSel]; omega
      | t => simp only [evalSel]; omega
      | key => exact absurd rfl hne
    · have heq := hkm rfl sl hsl
      subst heq
      simp only [↓reduceIte, keyNames_size, evalSel]
      unfold Data.keyOf
      rw [List.getD_eq_getElem?_getD]
      cases hget : D.keyTable[r.t]? with
      | none => simp
      | some k => simpa using hkeys k (List.mem_of_getElem? hget)
  · have h1 := hextras s hs e (mem_directions e)
    rw [hse] at h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h1
    exact h1

theorem stockCheck_BF : stockCheck BF.data = true := by decide +kernel

/-- `stockCheck` reads the shapes, the extras, the key table, the state count and the option
targets: it holds on a data with the stock and key table of a checked data whose option targets
are states. -/
theorem stockCheck_of_stock {D E : Data} (hs : D.slots = E.slots) (he : D.extras = E.extras)
    (hk : D.keyTable = E.keyTable) (hn : D.n = E.n)
    (ho : D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true)
    (hE : stockCheck E = true) : stockCheck D = true := by
  unfold stockCheck at hE ⊢
  rw [hs, he, hk, hn, ho, Bool.and_true]
  simp only [Bool.and_eq_true] at hE ⊢
  exact ⟨hE.1.1, hE.2⟩

/-- The option-target part of `stockCheck`. -/
theorem stockCheck_opts {D : Data} (h : stockCheck D = true) :
    D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) = true := by
  unfold stockCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The six replacement rows of the side digit target states. -/
theorem sideRows_targets :
    BFSide.bit0Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true ∧
      BFSide.bit1Rows.all (fun row => row.2.all fun o => decide (o.2 < 2904)) = true := by
  decide

theorem stockCheck_BF1e : stockCheck BF1e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF1e
      Tile.Construction.Select.ReachTable.extras_BF1e
    Tile.Construction.Select.ReachTable.keyTable_BF1e Tile.Construction.Select.ReachTable.n_BF1e
    (Tile.Construction.Select.ReachTable.optAll_BF1e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF2e : stockCheck BF2e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF2e
      Tile.Construction.Select.ReachTable.extras_BF2e
    Tile.Construction.Select.ReachTable.keyTable_BF2e Tile.Construction.Select.ReachTable.n_BF2e
    (Tile.Construction.Select.ReachTable.optAll_BF2e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

theorem stockCheck_BF3e : stockCheck BF3e.data = true :=
  stockCheck_of_stock Tile.Construction.Select.ReachTable.slots_BF3e
      Tile.Construction.Select.ReachTable.extras_BF3e
    Tile.Construction.Select.ReachTable.keyTable_BF3e Tile.Construction.Select.ReachTable.n_BF3e
    (Tile.Construction.Select.ReachTable.optAll_BF3e _ (stockCheck_opts stockCheck_BF)
        sideRows_targets.1
      sideRows_targets.2)
    stockCheck_BF

end Tile.Construction.Select.StoreSpelling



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

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The class sites of the BF0o stock are complete.** -/
theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF0o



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

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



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

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

end Tile.Construction.Select.StoreSpelling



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

/-- Two pieces admitting no start. -/
theorem noStartIn_append_both {p q pat : String} (hp : NoStartIn p pat) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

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

theorem pos_append_right (a : String) {b : String} (h : 0 < b.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

theorem names_eq (km : Bool) : names km = if km = true then keyNames else stationNames := by
  cases km <;> simp [names]

/-- A character `z` with `isSep z` is `,` or `]`. -/
theorem isSep_cases {z : Char} (h : isSep z = true) : z = ',' ∨ z = ']' := by
  simpa [isSep] using h

/-- `]` is not a digit of a numeral. -/
theorem rbr_not_mem_toString (n : Nat) : ']' ∉ (toString n).toList := by
  intro hm
  have hd : (']').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no `]`. -/
theorem stateText_rbr (s : StateName) : ']' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using rbr_not_mem_toString n
  | sel | al | pa | out => decide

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

theorem nameP_empty (km : Bool) : NameP km "" :=
  ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, by simp⟩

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

theorem station_nameP (a : ℕ) (ha : a < stationNames.size) : NameP false stationNames[a] := by
  have hb := stationName_noB a ha
  refine ⟨hb.1, hb.2.1, fun _ => hb.2.2, fun h => absurd h (by decide), ?_⟩
  simp only [stationNames, Array.getElem_map]
  intro z hz
  cases hs : isSep z with
  | false => rfl
  | true =>
    rcases isSep_cases hs with rfl | rfl
    · exact absurd hz (stateText_comma _)
    · exact absurd hz (stateText_rbr _)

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

theorem names_nameP (km : Bool) (a : ℕ) (ha : a < (names km).size) : NameP km (names km)[a] := by
  cases km
  · exact station_nameP a ha
  · exact key_nameP a ha

theorem tail_facts (E : TEntry) (hok : EntryOK E) (x y : String) (hx : NameP E.km x)
    (hy : NameP E.km y) :
    0 < (tailS E x y).utf8ByteSize ∧ NoByte 66 (tailS E x y) ∧ NoOcc (tailS E x y) "FUP0" := by
  obtain ⟨har, -, -, hP0, -, -, -, hP66, hmid66, hsuf66, hmid70, hsuf70, hocc, hstart, -, -,
    hkm⟩ := hok
  rcases h : E.ar with _ | _ | _ | n
  · simp only [tailS, h]
    exact ⟨hP0, hP66, hocc h⟩
  · simp only [tailS, h]
    refine ⟨pos_append_left _ hP0, hP66.append (hx.b66.append hsuf66), ?_⟩
    cases hk : E.km
    · exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
        ((hx.b70 hk).append hsuf70))
    · rw [(hkm hk).2]
      exact noOcc_of_noStartIn (noStartIn_append_both (hstart (by omega)) (hx.fup hk))
  · simp only [tailS, h]
    have hk : E.km = false := by
      cases hk : E.km
      · rfl
      · have := (hkm hk).1; omega
    refine ⟨pos_append_left _ hP0,
      hP66.append (hx.b66.append (hmid66.append (hy.b66.append hsuf66))), ?_⟩
    exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
      ((hx.b70 hk).append (hmid70.append ((hy.b70 hk).append hsuf70))))
  · omega

theorem tailS_toList (E : TEntry) (x y : String) :
    (tailS E x y).toList = tailL E x.toList y.toList := by
  rcases h : E.ar with _ | _ | _ | n <;> simp [tailS, tailL, h, String.toList_append]

theorem tailL_pre (E : TEntry) (xs ys : List Char) : ∃ R, tailL E xs ys = E.P ++ R := by
  rcases h : E.ar with _ | _ | _ | n <;> simp only [tailL, h]
  · exact ⟨[], (List.append_nil _).symm⟩
  all_goals exact ⟨_, rfl⟩

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Select.OddElbowFaces
section

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowFaces

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Decoder Tile.Construction.Select.OddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

/-- SA preserves its other directions and moves only its west label. -/
theorem sa_face_source (a : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.saKind a).face e = some f) :
    a.face e = some f ∨ a.fxm = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.saKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- Every nonblank elbow face uses one of the two supplied store labels. -/
theorem elbow_face_source (a b : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.elbowKind a b).face e = some f) :
    a.fxm = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.elbowKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- SB preserves its other directions and receives the second moved label. -/
theorem sb_face_source (b c : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.sbKind b c).face e = some f) :
    c.face e = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.sbKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- An arbitrary direction of the first rewrite is old in that direction,
or is one of the two store labels of the actual matching triple. -/
theorem elbow_face_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots)
      (e : Direction 3) (f : Nat × List Sel), x.2.1.face e = some f →
        (∃ y ∈ slots, y.2.1.face e = some f) ∨
          a.2.1.fxm = some f ∨ b.2.1.fzp = some f := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx e f hf
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hmatch] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · rcases sa_face_source a.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inl rfl), hold⟩
        · exact Or.inr (Or.inl hnew)
      · exact Or.inr (elbow_face_source a.2.1 b.2.1 e f hf)
      · rcases sb_face_source b.2.1 c.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨c, List.mem_cons_of_mem a
            (List.mem_cons_of_mem b (List.mem_cons.mpr (Or.inl rfl))), hold⟩
        · exact Or.inr (Or.inr hnew)
      · exact Or.inl ⟨x, List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)), hf⟩
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx e f hf
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl hhead), hf⟩
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx e f hf with ⟨y, hy, hfy⟩ | hnew
        · exact Or.inl ⟨y, List.mem_cons_of_mem p hy, hfy⟩
        · exact Or.inr hnew

/-- Both exceptional labels belong to the very same actual first triple.
This projects precisely the accepted first-store boundary, not its tail. -/
theorem odd_first_store_sources (k : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData k).slots read write).drop 8 = a :: b :: c :: rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true ∧
      a.2.1.fxm = some ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∧
      b.2.1.fzp = some ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  fin_cases k <;> cases read <;> cases write
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

/-- Same-direction source provenance specialized to the actual odd slots. -/
theorem odd_elbow_face_source (k : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
        ((Tile.Construction.Family.Select.oddData k).slots read write))
    (e : Direction 3) (f : Nat × List Sel) (hf : x.2.1.face e = some f) :
    (∃ y ∈ (Tile.Construction.Family.Select.oddData k).slots read write, y.2.1.face e = some f) ∨
      f = ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∨
      f = ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  obtain ⟨a, b, c, rest, hdrop, hmatch, hfirst, hsecond⟩ :=
    odd_first_store_sources k read write
  rcases elbow_face_of_skips (odd_source_skips_first_store k read write)
      a b c rest hmatch hdrop x hx e f hf with hold | hnew | hnew
  · exact Or.inl hold
  · exact Or.inr (Or.inl (Option.some.inj (hnew.symm.trans hfirst)))
  · exact Or.inr (Or.inr (Option.some.inj (hnew.symm.trans hsecond)))

end Tile.Construction.Select.OddElbowFaces



end

-- source: Tile.Construction.Native.SelectClassifierInverse
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace

/-- Inverting physical family membership yields the actual source station
leaf or the actual symbolic keyed-return constructor, with no stock census. -/
theorem physical_source_inv (d : Fin 4) (τ : PhysicalTile 3 String)
    (ht : τ ∈ (Tile.Construction.Family.Select.physicalFamily d).stock) :
    (∃ (odd : Bool) (t : PTile), t ∈ (installedData d odd).stock ∧
      τ = renderSelect d odd t) ∨
    (∃ i : Tile.Construction.Family.SelectKeyedRoute.Index,
      τ = Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
        (Tile.Construction.Family.SelectKeyedRoute.sourceTile d i)) := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at ht
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
  change σ ∈ ((Tile.Construction.Family.Select.stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)).stock at hσ
  rw [Tile.Construction.Family.Family.stock_union] at hσ
  rcases Finset.mem_union.mp hσ with hs | hr
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hu
    rcases Finset.mem_union.mp hu with he | ho
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp he
      left
      refine ⟨false, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
    · obtain ⟨t, hsource, rfl⟩ := Finset.mem_image.mp ho
      left
      refine ⟨true, t, hsource, ?_⟩
      congr 1
      funext q
      simp only [GlueLift.liftTile_apply, Option.map_map]
      rfl
  · obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact Or.inr ⟨i, congrArg (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)) hi.symm⟩

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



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

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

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

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Select.Fibres
section

set_option autoImplicit false

namespace Tile.Construction.Select.Fibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Select.Select (Label PTile Data)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp liftTile_comp DigitBF)

theorem render_face_opp (k : Fin 4) (odd : Bool) (s : PTile) (e : Direction 3) :
    renderSelect k odd s (σk k e).opposite =
      (s e.opposite).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k (odd, l))) := by
  rw [σk_opp]
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

end Tile.Construction.Select.Fibres



end

-- source: Tile.Construction.Orientation.CertSelNativeProved
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk σk_opp DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

section Checks

/-- `faceCheck` reads only the shapes. -/
theorem faceCheck_congr {D E : Data} (hs : D.slots = E.slots) : faceCheck D = faceCheck E := by
  unfold faceCheck
  rw [hs]

theorem faceCheck_BF : faceCheck BF.data = true := by decide +kernel

theorem faceCheck_BF1e : faceCheck BF1e.data = true :=
  (faceCheck_congr BF1e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF2e : faceCheck BF2e.data = true :=
  (faceCheck_congr BF2e.slots_eq).trans faceCheck_BF

theorem faceCheck_BF3e : faceCheck BF3e.data = true :=
  (faceCheck_congr BF3e.slots_eq).trans faceCheck_BF

theorem readOneCheck_BF : readOneCheck BF.data = true := by decide +kernel

/-- Overwriting an entry by a one-option row keeps the predicate of `readOneCheck`. -/
theorem readOne_set (x : List (Bool × ℕ)) (hx : x.length = 1) :
    ∀ (n : ℕ) (l : List (List (Bool × ℕ))) (j : ℕ),
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) n l = true →
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) n (l.set j x) = true
  | _, [], _, h => by
      rw [List.set_nil]
      exact h
  | n, _ :: ys, 0, h => by
      rw [List.set_cons_zero]
      simp only [allIdx, Bool.and_eq_true] at h ⊢
      exact ⟨by simp [hx], h.2⟩
  | n, _ :: ys, j + 1, h => by
      rw [List.set_cons_succ]
      simp only [allIdx, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, readOne_set x hx (n + 1) ys j h.2⟩

/-- Overwrites by one-option rows keep the predicate of `readOneCheck`. -/
theorem readOne_setRows (rows : List (ℕ × List (Bool × ℕ)))
    (hr : rows.all (fun row => decide (row.2.length = 1)) = true) :
    ∀ t : List (List (Bool × ℕ)),
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0 t = true →
      allIdx (fun i l => decide (i % 2 = 0) || decide (l.length = 1)) 0
        (BFSide.setRows t rows) = true := by
  induction rows with
  | nil => intro t h; exact h
  | cons row rows ih =>
      intro t h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact ih hr.2 (t.set row.1 row.2) (readOne_set row.2 hr.1 0 t row.1 h)

theorem readOneCheck_BF1e : readOneCheck BF1e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF1e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem readOneCheck_BF2e : readOneCheck BF2e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF2e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem readOneCheck_BF3e : readOneCheck BF3e.data = true := by
  unfold readOneCheck
  rw [Tile.Construction.Select.ReachTable.optTable_BF3e]
  unfold BFSide.optTable
  exact readOne_setRows _ (by decide) _ (readOne_setRows _ (by decide) _ readOneCheck_BF)

theorem faceCheck_tab (k : Fin 4) : faceCheck (tab k).base.data = true :=
  match k with
  | 0 => faceCheck_BF
  | 1 => faceCheck_BF1e
  | 2 => faceCheck_BF2e
  | 3 => faceCheck_BF3e

theorem readOneCheck_tab (k : Fin 4) : readOneCheck (tab k).base.data = true :=
  match k with
  | 0 => readOneCheck_BF
  | 1 => readOneCheck_BF1e
  | 2 => readOneCheck_BF2e
  | 3 => readOneCheck_BF3e

theorem optTable_opts {D : Data} (hW : D.WF) (s : ℕ) (hs : s < D.n) (b : Bool) :
    D.optTable[2 * s + b.toNat]? = some (D.opts s b) := by
  have hi : 2 * s + b.toNat < D.optTable.length := by
    rw [hW.optLen]; cases b <;> simp [Bool.toNat] <;> omega
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Every state has one read-one option.** -/
theorem readOne {D : Data} (hW : D.WF) (h : readOneCheck D = true) (s : ℕ) (hs : s < D.n) :
    (D.opts s true).length = 1 := by
  have hidx := optTable_opts hW s hs true
  have h1 := allIdx_get _ 0 D.optTable (2 * s + Bool.toNat true) (D.opts s true) h hidx
  simp only [Nat.zero_add, Bool.toNat_true, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1

/-- Two read-one rows of one state have the same written bit. -/
theorem row_bp_eq {D : Data} (hW : D.WF) (h1 : readOneCheck D = true) (r r' : Row)
    (hr : r ∈ D.rows) (hr' : r' ∈ D.rows) (hb : r.b = true) (hb' : r'.b = true)
    (hs : r'.s = r.s) : r.bp = r'.bp := by
  obtain ⟨hsn, hm⟩ := (D.mem_rows r).1 hr
  obtain ⟨-, hm'⟩ := (D.mem_rows r').1 hr'
  rw [hb] at hm
  rw [hb', hs] at hm'
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp (readOne hW h1 r.s hsn)
  rw [ho, List.mem_singleton] at hm hm'
  exact (Prod.mk.inj (hm.trans hm'.symm)).1

end Checks

section Checked

end Checked

section H023

end H023

section H1

end H1

section Strings

/-- After a shared literal prefix `P`, a `station ++ fld D` tail against `nm ++ fld E`:
the station names agree and `D = E`. -/
theorem field_eq {P nm st : String} {D E : Char} {suf suf' : List Char}
    (hnm : ',' ∉ nm.toList) (hst : ',' ∉ st.toList)
    (h : P.toList ++ ((st ++ fld D).toList ++ suf) = (P ++ (nm ++ fld E)).toList ++ suf') :
    st.toList = nm.toList ∧ D = E := by
  unfold fld at h
  simp only [String.toList_append, List.append_assoc] at h
  have h2 := List.append_cancel_left h
  have h3 : st.toList ++ ',' :: (D :: (']' :: ']' :: ']' :: suf)) =
      nm.toList ++ ',' :: (E :: (']' :: ']' :: ']' :: suf')) := by
    simpa using h2
  obtain ⟨hs, hd⟩ := sep_inj ',' _ _ _ _ hst hnm h3
  exact ⟨hs, (List.cons.inj hd).1⟩

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

end Fan

section H4

end H4

section Assembly

variable {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}

end Assembly

end Tile.Construction.Orientation.CertSelNativeProved



end

-- source: Tile.Construction.Orientation.SelectHeader
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

/-- No face of an actual CBP source is a DELAY boundary query. -/
theorem cbp_query_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
        frame) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q frame)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).1 q frame e]
      at hm
  exact Finset.notMem_empty _ hm

theorem cbp_not_E (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) : tile ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx tile hE
  exact cbp_query_ne k tile ht e
    (.excursion mode parity phase bit first final index) frame hface

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Odd.AlignHeaderAndEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

/-- Reuse the installed stock-validity contract; no new stock check. -/
theorem even_stock_valid (side : Fin 4) :
    stockCheck (Tile.Construction.Family.Select.evenData side) = true := by
  fin_cases side
  · exact stockCheck_BF
  · exact stockCheck_BF1e
  · exact stockCheck_BF2e
  · exact stockCheck_BF3e

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory



end

-- source: Tile.Construction.Odd.SlotReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

attribute [local irreducible] Data.stock Data.rows Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Rows depend only on the original number of states and option list.
No symbolic shapes, keys, slots or stocks are identified by this lemma. -/
theorem rows_of_machine (D E : Data) (hn : D.n = E.n)
    (ho : D.optTable = E.optTable) : D.rows = E.rows := by
  unfold Data.rows Data.opts
  rw [hn,ho]

/-- Same-side original machine fields are identical; the odd elbow only
changes the source geometry.  Different sides are never identified. -/
theorem rows_eq_even (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).elbow.rows =
        (Tile.Construction.Family.Select.evenData side).rows := by
  rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow]
  apply rows_of_machine
  · fin_cases side <;> rfl
  · fin_cases side <;> rfl

/-- Reuse the original checked read-one option uniqueness on actual odd
rows, with their source index and both original written bits retained. -/
theorem row_bp_eq (side : Fin 4) (r r' : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows)
    (hr' : r' ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows)
    (hb : r.b = true) (hb' : r'.b = true) (hs : r'.s = r.s) : r.bp = r'.bp := by
  have he := Tile.Construction.Orientation.CertSelNativeProved.tab_data side
  apply Tile.Construction.Orientation.CertSelNativeProved.row_bp_eq
      (Tile.Construction.Labels.SelExhaustion.tab side).base.wf
    (Tile.Construction.Orientation.CertSelNativeProved.readOneCheck_tab side) r r' _ _ hb hb' hs
  · rw [he,← rows_eq_even side]
    exact hr
  · rw [he,← rows_eq_even side]
    exact hr'

/-- The public query's own row and indexed slot give intrinsic validity. -/
theorem query_valid (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l) :
    (∃ entry, oddTemplates[l.1]? = some entry) ∧ ∃ v, nativeSpell? true l = some v :=
  stock_valid side _ ((Tile.Construction.Family.Select.oddData side).elbow.tile_mem_stock r hr x
    (List.mem_of_getElem? hx)) d l hf

/-- Conversion at abstract arrays avoids unfolding the installed dictionaries
when the native spelling's original conditional is specialized. -/
theorem lookup_true_of {α : Type} (A B : Array α) (i : Nat) (a : α)
    (ha : A[i]? = some a) : (if true then A else B)[i]? = some a := by
  change A[i]? = some a
  exact ha

/-- The existing scanner, with the successful original lookup held abstract.
No odd descriptor array is evaluated and no extra numeric bound is assumed. -/
theorem native_cases (c : Nat) (vs : List Nat) (ar : Nat) (km : Bool) (t v : String)
    (ht : oddTemplates[c]? = some (ar,km,t)) (hv : nativeSpell? true (c,vs) = some v) :
    (ar = 0 ∧ vs = [] ∧ v = t) ∨
    (ar = 1 ∧ ∃ a, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      vs = [a] ∧ v = t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]) ∨
    (ar = 2 ∧ ∃ a b, ∃ ha : a < (Tile.Construction.Select.SpellInj.names km).size,
      ∃ hb : b < (Tile.Construction.Select.SpellInj.names km).size, vs = [a,b] ∧
      v = (t.replace "{0}" (Tile.Construction.Select.SpellInj.names km)[a]).replace "{1}"
        (Tile.Construction.Select.SpellInj.names km)[b]) := by
  have ht' := lookup_true_of oddTemplates evenTemplates c (ar,km,t) ht
  unfold nativeSpell? at hv
  generalize (if true then oddTemplates else evenTemplates) = T at ht' hv
  generalize (if true then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht'] at hv
  dsimp only at hv
  rw [Tile.Construction.Select.SpellInj.names_eq]
  generalize (if km = true then keyNames else stationNames) = N at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨e,rest⟩⟩⟩ <;> rcases ar with _ | _ | _ | ar <;>
    simp at hv
  · exact Or.inl ⟨rfl,rfl,hv.symm⟩
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact Or.inr (Or.inl ⟨rfl,a,ha,rfl,(Option.some.inj hxv).symm⟩)
  · obtain ⟨x,hx,hxv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨y,hy,hyv⟩ := Option.bind_eq_some_iff.mp hxv
    obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    obtain ⟨hb,rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    exact Or.inr (Or.inr ⟨rfl,a,b,ha,hb,rfl,(Option.some.inj hyv).symm⟩)

/-- Project only the six original complete site slices.  This does not
construct a new class checker or evaluate shapes/rows/stocks. -/
theorem original_alias_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : AliasClass c) :
    b = true ∧ bp = aliasWrite c ∧ A = [Sel.s] := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change (b,bp,e,x.2.1,x.2.2) ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  all_goals rcases hs with hs | hs
  all_goals simp only [Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
  all_goals rw [hkind] at hf
  all_goals simp only [BF0o.k191,BF0o.k192,BF0o.k193,BF0o.k194,BF0o.k195,
    BF0o.k250,BF0o.k251,BF0o.k252,Kind.face,xm,xp,ym,yp] at hf
  all_goals exact ⟨rfl,rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩

/-- Alias provenance stays at the actual source row through the elbow.
Moved store bonds have different original classes and cannot be aliases. -/
theorem slot_alias_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : AliasClass c) :
    r.b = true ∧ r.bp = aliasWrite c ∧ A = [Sel.s] := by
  have slots : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp) := hx
  rcases Tile.Construction.Select.OddElbowFaces.odd_elbow_face_source side r.b r.bp x slots e (c,A)
      hf with
    ⟨y,hy,hyf⟩ | first | second
  · have same : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      BF0o.data.slots r.b r.bp := by
      fin_cases side <;> rfl
    rw [same] at hy
    exact original_alias_source r.b r.bp y hy e c A hyf hc
  · have eq := congrArg Prod.fst first
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowSemantic.firstStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega
  · have eq := congrArg Prod.fst second
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowFaces.secondStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega

/-- Every actual stock alias has read-one, its original written bit and
its same source-only value.  Extras are included and excluded directly. -/
theorem stock_alias_source (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (e : Direction 3)
    (l : Label) (hf : t e = some l) (hc : AliasClass l.1) :
    ∃ r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows,
      r.b = true ∧ r.bp = aliasWrite l.1 ∧ l.2 = [r.s] := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock t).mp ht with
    ⟨r,hr,x,hx,rfl⟩ | extra
  · change (x.2.1.face e).map _ = some l at hf
    obtain ⟨⟨c,A⟩,symbolic,values⟩ := Option.map_eq_some_iff.mp hf
    have ceq : c = l.1 := congrArg Prod.fst values
    have veq : A.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r) = l.2 :=
      congrArg Prod.snd values
    have source := slot_alias_source side r x hx e c A symbolic (ceq ▸ hc)
    refine ⟨r,hr,source.1,by simpa only [ceq] using source.2.1,?_⟩
    rw [source.2.2,List.map_cons,List.map_nil,evalSel] at veq
    exact veq.symm
  · have same : (Tile.Construction.Family.Select.oddData side).elbow.extras = BF0o.extras := by
      fin_cases side <;> rfl
    rw [same] at extra
    change t ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at extra
    simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl | rfl | rfl | rfl
    all_goals rcases e with ⟨axis,sign⟩
    all_goals fin_cases axis <;> cases sign
    all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
      mk,xm,xp,ym,yp,zm,zp] at hf
    all_goals cases hf
    all_goals rcases hc with hc | hc | hc | hc | hc | hc <;> omega

/-- Two different original alias classes with the same values cannot
coexist as faces of actual whole stock tiles. -/
theorem aliases_contra (side : Fin 4) (t t' : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht' : t' ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (e e' : Direction 3) (l l' : Label) (hf : t e = some l) (hf' : t' e' = some l')
    (hc : AliasClass l.1) (hc' : AliasClass l'.1) (values : l'.2 = l.2)
    (different : aliasWrite l.1 ≠ aliasWrite l'.1) : False := by
  obtain ⟨r,hr,read,write,vals⟩ := stock_alias_source side t ht e l hf hc
  obtain ⟨r',hr',read',write',vals'⟩ := stock_alias_source side t' ht' e' l' hf' hc'
  have state : r'.s = r.s := by simpa only [vals,vals',List.cons.injEq,and_true] using values
  have same := row_bp_eq side r r' hr hr' read read' state
  exact different (write.symm.trans (same.trans write'))

namespace Grammar

open Tile.Checker.CBPDescriptor

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

/-- The semantic source form is exactly the original scanner's template,
including its arity and key-mode flag. -/
theorem Form.entry_render (form : Form) :
    (form.asEntry.ar,form.asEntry.km,form.asEntry.tmpl) = form.render := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | guide fork | lo fork =>
      cases fork
      all_goals
        dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
          endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,
              Tile.Checker.CBPDescriptor.Head.text,
          Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
          Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
              bitText]
        simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
        all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
          if_true,if_false]
  | _ =>
      dsimp only [Form.asEntry,Form.render,entry,oneEntry,twoEntry,tailName,pairMid,pairBody,
        endIndex,Tile.Construction.Select.SpellInj.TEntry.tmpl,Tile.Checker.CBPDescriptor.Head.text,
        Tile.Checker.CBPDescriptor.Head.suffix,Tile.Checker.CBPDescriptor.StoreRole.text,
        Tile.Checker.CBPDescriptor.StoreRole.body,Tile.Checker.CBPDescriptor.StoreRole.fields,
            bitText]
      simp only [String.ofList_toList,← String.append_assoc,String.reduceAppend]
      all_goals simp only [String.append_assoc,String.reduceAppend,Bool.false_eq_true,
        if_true,if_false]

open Tile.Construction.Select.StoreSpelling

/-- Arbitrary filled names cannot change their preceding source head. -/
theorem headTag_tail (form : Form) (xs ys : List Char) :
    headTag (tailL form.asEntry xs ys) = form.tag := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,tailL,CBPDescriptor.StoreRole.fields]
        simp only [String.toList_append]
        rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry,tailL]
        rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry,tailL]
      simp only [String.toList_append]
      rfl

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj Tile.Construction.Labels.StringReplaceCertificate

/-- Original placeholder replacement on an odd source template, with its
lookup and name bounds produced by the actual successful scanner. -/
theorem raw_form (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧ v = "c43-r1-BF0" ++ tailS E x y := by
  obtain ⟨har, -, -, -, hP123, hmid123, hsuf123, -, -, -, -, -, -, -, hsuf, -, -⟩ := hok
  rcases native_cases c vs E.ar E.km E.tmpl v ht hv with
    ⟨h0, rfl, rfl⟩ | ⟨h1, a, ha, rfl, rfl⟩ | ⟨h2, a, b, ha, hb, rfl, rfl⟩
  · refine ⟨"", "", Or.inl ⟨h0, rfl⟩, nameP_empty _, nameP_empty _, ?_⟩
    simp only [TEntry.tmpl, tailS, h0]
  · refine ⟨_, "", Or.inr (Or.inl ⟨h1, a, ha, rfl, rfl⟩), names_nameP _ a ha, nameP_empty _, ?_⟩
    have ht1 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++ ("{0}" ++ String.ofList E.suf) := by
      simp only [TEntry.tmpl, h1, String.append_assoc]
    rw [ht1, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (hsuf (by omega)).2 (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123))
      (noStartIn_of_noByte' 123 h0P0 hbP0 hsuf123)]
    simp only [tailS, h1, String.append_assoc]
  · have hx := names_nameP _ a ha
    refine ⟨_, _, Or.inr (Or.inr ⟨h2, a, b, ha, hb, rfl, rfl, rfl⟩), hx, names_nameP _ b hb, ?_⟩
    have ht2 : E.tmpl = ("c43-r1-BF0" ++ String.ofList E.P) ++
        ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) := by
      simp only [TEntry.tmpl, h2, String.append_assoc]
    have hB : NoStartIn (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)) "{0}" :=
      noStartIn_append_both (noStartIn_of_noByte' 123 h0P0 hbP0 hmid123)
        (noStartIn_append' 123 h0P0 hbP0 (by decide) hsuf123)
    rw [ht2, replace_one _ "{0}" _ _ (by decide) (pos_append_left _ (by decide))
      (pos_append_right _ (pos_append_left _ (by decide)))
      (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP123)) hB]
    rw [show ("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++
        (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf))) =
        (("c43-r1-BF0" ++ String.ofList E.P) ++ ((names E.km)[a] ++ String.ofList E.mid)) ++
          ("{1}" ++ String.ofList E.suf) by simp only [String.append_assoc]]
    rw [replace_one _ "{1}" _ _ (by decide) (pos_append_left _ (pos_append_left _ (by decide)))
      (hsuf (by omega)).2
      (noStartIn_of_noByte' 123 h0P1 hbP1
        ((NoByte.append (by decide) hP123).append (hx.b123.append hmid123)))
      (noStartIn_of_noByte' 123 h0P1 hbP1 hsuf123)]
    simp only [tailS, h2, String.append_assoc]

/-- The actual side substitution, retaining both original filled names. -/
theorem spell_form (k : Fin 4) (c : ℕ) (vs : List ℕ) (v : String) (E : TEntry) (hok : EntryOK E)
    (ht : oddTemplates[c]? = some (E.ar, E.km, E.tmpl))
    (hv : nativeSpell? true (c, vs) = some v) :
    ∃ x y, Fills E vs x y ∧ NameP E.km x ∧ NameP E.km y ∧
      spell k (true, (c, vs)) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ tailS E x y) := by
  obtain ⟨x, y, hf, hx, hy, rfl⟩ := raw_form c vs v E hok ht hv
  refine ⟨x, y, hf, hx, hy, ?_⟩
  obtain ⟨h0, hB, hF⟩ := tail_facts E hok x y hx hy
  show sideSpell k ((nativeSpell? true (c, vs)).getD _) = _
  rw [hv, Option.getD_some]
  exact side_tail k _ h0 hB hF

/-- Equal spellings of actual original stock labels have identical numeric
classes and values.  The real read-one row law discharges every alias. -/
theorem stock_spell_injective (side : Fin 4) (t t' : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht' : t' ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (e e' : Direction 3) (l l' : Label) (hf : t e = some l) (hf' : t' e' = some l')
    (h : spell side (true,l') = spell side (true,l)) : l' = l := by
  obtain ⟨hT,hv⟩ := stock_valid side t ht e l hf
  obtain ⟨hT',hv'⟩ := stock_valid side t' ht' e' l' hf'
  obtain ⟨hclass,hvalues⟩ := spell_reflection side l l' hT hv hT' hv' h
  rcases hclass with hc | ⟨ha',ha,hwrite⟩
  · exact Prod.ext hc hvalues
  · exact False.elim (aliases_contra side t' t ht' ht e' e l' l hf' hf ha' ha hvalues.symm hwrite)

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

/-- The same parity read is fixed before arbitrary filled names in every
original odd semantic constructor. -/
theorem odd_tail_parity (form : Form) (xs ys : List Char) :
    scanParity (Tile.Construction.Select.SpellInj.tailL form.asEntry xs ys) = some true := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,Tile.Construction.Select.SpellInj.tailL,StoreRole.fields]
        simp only [String.toList_append]
        rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry,Tile.Construction.Select.SpellInj.tailL]
        rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry,Tile.Construction.Select.SpellInj.tailL]
      simp only [String.toList_append]
      rfl

end Grammar

/-- Project exactly the original first six complete class-site slices.
These are source statements; no source state or row is instantiated. -/
theorem original_low_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  interval_cases c
  all_goals first | (change _ ∈ ([] : List Site) at hs; cases hs) | skip
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k1,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals first
      | exact Or.inl ⟨rfl,Or.inl rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
      | exact Or.inl ⟨rfl,Or.inr rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k132,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals apply Or.inr
    all_goals first
      | exact ⟨rfl,Or.inl ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩
      | exact ⟨rfl,Or.inr ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩

theorem slot_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have slots : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp) := hx
  rcases Tile.Construction.Select.OddElbowFaces.odd_elbow_face_source side r.b r.bp x slots e (c,A)
      hf with
    ⟨y,hy,hyf⟩ | first | second
  · have same : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      BF0o.data.slots r.b r.bp := by
      fin_cases side <;> rfl
    rw [same] at hy
    exact original_low_source r.b r.bp y hy e c A hyf hc
  · have eq := congrArg Prod.fst first
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowSemantic.firstStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega
  · have eq := congrArg Prod.fst second
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowFaces.secondStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega

/-- An actual low-class query preserves its source-only selectors through
the original elbow, at the very same arbitrary machine row. -/
theorem query_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r e = some l)
        (hc : l.1 ≤ 5) :
    (l = (4,[r.s]) ∧ (e = xp ∨ e = xm)) ∨
      (l.1 = 5 ∧ ((e = zm ∧ l.2 = [r.s]) ∨ (e = zp ∧ l.2 = [r.t]))) := by
  change (x.2.1.face e).map _ = some l at hf
  obtain ⟨⟨c,A⟩,symbolic,values⟩ := Option.map_eq_some_iff.mp hf
  have ceq : c = l.1 := congrArg Prod.fst values
  have veq : A.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r) = l.2 :=
    congrArg Prod.snd values
  rcases slot_low_source side r x hx e c A symbolic (ceq ▸ hc) with ⟨rfl,hdir,rfl⟩ | ⟨rfl,hrole⟩
  · apply Or.inl
    refine ⟨Prod.ext ceq.symm ?_,hdir⟩
    simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm
  · apply Or.inr
    refine ⟨ceq.symm,?_⟩
    rcases hrole with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · exact Or.inl ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩
    · exact Or.inr ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩

namespace Grammar

open Tile.Construction.Select.SpellInj

/-- The head and parity are fixed on the source prefix even when an
arbitrary additional frame suffix is appended to the eventual label. -/
theorem prefix_features (form : Form) (tail : List Char) :
    headTag (form.asEntry.P ++ tail) = form.tag ∧
      scanParity (form.asEntry.P ++ tail) = some true := by
  cases form with
  | store role =>
      cases role
      all_goals
        dsimp only [Form.asEntry,twoEntry,Tile.Checker.CBPDescriptor.StoreRole.fields]
        try simp only [String.toList_append]
        constructor <;> rfl
  | guide b =>
      cases b
      all_goals
        dsimp only [Form.asEntry,oneEntry]
        constructor <;> rfl
  | _ =>
      dsimp only [Form.asEntry,oneEntry,twoEntry]
      try simp only [String.toList_append]
      constructor <;> rfl

theorem tail_features (form : Form) (xs ys suffix : List Char) :
    headTag (tailL form.asEntry xs ys ++ suffix) = form.tag ∧
      scanParity (tailL form.asEntry xs ys ++ suffix) = some true := by
  obtain ⟨R,hR⟩ := tailL_pre form.asEntry xs ys
  simpa only [hR,List.append_assoc] using prefix_features form (R ++ suffix)

/-- Generic station-name delimiter reflection, with both frame suffixes
kept arbitrary. Only the fixed digit after the name is compared. -/
theorem north_digit (P nm : String) (D E : Char) (xs suffix suffix' : List Char)
    (hnm : ',' ∉ nm.toList) (hxs : ∀ c ∈ xs, isSep c = false)
    (h : (P.toList ++ (xs ++ (Tile.Construction.Orientation.CertSelNativeProved.fld D).toList)) ++
        suffix =
      (P ++ (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld E)).toList ++ suffix') :
          D = E := by
  have hs : ',' ∉ (String.ofList xs).toList := by
    intro hm
    rw [String.toList_ofList] at hm
    have impossible := hxs ',' hm
    cases impossible
  apply (Tile.Construction.Orientation.CertSelNativeProved.field_eq (P := P) (nm := nm)
      (st := String.ofList xs)
    (D := D) (E := E) (suf := suffix) (suf' := suffix') hnm hs _).2
  simpa only [String.toList_append,String.toList_ofList,List.append_assoc] using h

/-- An original odd lo3 launch fixes the source class for any comma-free
name, including the actual ALIGN/PACE names outside the foreign-tail list. -/
theorem lo_launch_class (f : Form) (c : Nat) (hpos : f.Pos c)
    (xs ys suffix suffix' : List Char) (hxs : ∀ a ∈ xs, isSep a = false)
    (nm : String) (hnm : ',' ∉ nm.toList)
    (heq : tailL f.asEntry xs ys ++ suffix =
      (":north[north17[base,lo[o,o:k" ++
          (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld '3')).toList ++ suffix') :
          c = 5 := by
  have htag := congrArg headTag heq
  rw [(tail_features f xs ys suffix).1] at htag
  have hhead : headTag ((":north[north17[base,lo[o,o:k" ++
      (nm ++ Tile.Construction.Orientation.CertSelNativeProved.fld '3')).toList ++ suffix') =
          5 := by
    simp only [String.toList_append,List.append_assoc]
    rfl
  rw [hhead] at htag
  cases f <;> simp [Form.tag] at htag
  rename_i zero
  cases zero
  · exact hpos
  · exfalso
    apply (show ('0' : Char) ≠ '3' by decide)
    apply north_digit ":north[north17[base,lo[o,o:k" nm '0' '3' xs suffix suffix' hnm hxs
    exact heq

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

/-- The original keyed grammar contains tail edges, other edges and reset
ports, with no reset-start constructor. Path ordinals remain symbolic. -/
theorem keyedTail_tags (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    headTag (keyedTail parity key p).toList = 0 ∨
      headTag (keyedTail parity key p).toList = 3 ∨
      headTag (keyedTail parity key p).toList = 17 := by
  cases p <;> dsimp only [keyedTail,Tile.Construction.Family.SelectKeyedRoute.stem]
  all_goals simp only [String.toList_append,List.append_assoc]
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem keyedTail_not_resetStart (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    resetStart (keyedTail parity key p).toList = false := by
  cases p <;> dsimp only [keyedTail,Tile.Construction.Family.SelectKeyedRoute.stem]
  all_goals simp only [String.toList_append,List.append_assoc]
  all_goals rfl

/-- Ordinary keyed-return ports cannot spell a positioned station class
at least four; the only tail templates are the four original extras. -/
theorem keyedTail_ne (form : Form) (c : Nat) (hpos : form.Pos c) (hge : 4 ≤ c)
    (xs ys : List Char) (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    tailL form.asEntry xs ys ≠ (keyedTail parity key p).toList := by
  intro heq
  have htag := congrArg headTag heq
  rw [headTag_tail] at htag
  rcases keyedTail_tags parity key p with ht | ht | ht
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag
    rename_i key'
    change c = key'.val at hpos
    have hb := key'.isLt
    omega
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag
    have he := congrArg resetStart heq
    have hs : resetStart (tailL Form.reset.asEntry xs ys) = true := rfl
    rw [hs,keyedTail_not_resetStart] at he
    cases he
  · rw [ht] at htag
    cases form <;> simp [Form.tag] at htag

theorem keyed_spell_tail (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hne : p ≠ .launch) :
    Tile.Construction.Family.SelectKeyedRoute.spell side parity key p =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++ keyedTail parity key p) := by
  cases p <;> try exact (hne rfl).elim
  all_goals
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,keyedTail,
      Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
    rfl

end Grammar

theorem query_class_ge (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l) : 4 ≤
        l.1 := by
  by_contra hge
  rcases query_low_source side r x (List.mem_of_getElem? hx) d l hf (by omega) with
    ⟨hl,-⟩ | ⟨hc,-⟩
  · have hc := congrArg Prod.fst hl
    omega
  · omega

/-- The complete actual source query excludes every nonlaunch keyed port,
including its arbitrary key and original symbolic route index. -/
theorem query_keyed_nonlaunch_ne (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) (hne : p ≠ .launch) :
    Tile.Construction.Family.SelectKeyedRoute.spell side parity key p ≠ spell side (true,l) := by
  intro heq
  obtain ⟨⟨value,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup l.1 value ht
  rw [hrender,← form.entry_render] at ht
  obtain ⟨a,b,-,ha,hb,hs⟩ := spell_form side l.1 l.2 v form.asEntry form.entry_ok ht hv
  rw [Grammar.keyed_spell_tail side parity key p hne,hs] at heq
  have hh := congrArg String.toList heq
  simp only [String.toList_append] at hh
  have ht := (List.append_cancel_left (List.append_cancel_left hh)).symm
  rw [Tile.Construction.Select.SpellInj.tailS_toList] at ht
  exact Grammar.keyedTail_ne form l.1 hpos (query_class_ge side r j x hx d l hf)
    a.toList b.toList parity key p ht

/-- A full original odd numeric tile lies in the installed physical family. -/
theorem odd_render_owning (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
        (Tile.Construction.Family.Select.physicalFamily side).stock := by
  have htag : GlueLift.liftTile (fun l => (true,l)) v ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨GlueLift.liftTile (spell side)
    (GlueLift.liftTile (fun l => (true,l)) v),?_,?_⟩
  · change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily side).union
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily side)).stock
    rw [Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Family.Select.stationStringFamily,
        Tile.Construction.Family.Family.stock_lift]
    exact Finset.mem_image.mpr ⟨_,htag,rfl⟩
  · rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]
    rfl

/-- Both original deletions preserve this same full odd receiver. -/
theorem odd_receiver_survives (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) (d : Direction 3)
        (l : Label)
    (hf : v d.opposite = some l) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hown := odd_render_owning side v hv
  obtain ⟨⟨entry,ht⟩,w,hw⟩ := stock_valid side v hv d.opposite l hf
  obtain ⟨rest,he⟩ := spell_bf_of_some true side l entry ht w hw
  have hd : Tile.Construction.Labels.SelExhaustion.DigitBF side (spell side (true,l)) := ⟨rest,he⟩
  have hb := (hd.append (Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side))).BFNs
  have hface : Tile.Construction.Native.SelectClassifier.renderSelect side true v
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l))) := by
    rw [Tile.Construction.Select.Fibres.render_face_opp,hf]
    rfl
  have member : Tile.Construction.Native.SelectClassifier.renderSelect side true v ∈
      Tile.Construction.Labels.Inventory.r5Inventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp side,hown⟩,hface⟩
  have fibre := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
    (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side) (spell side (true,l))))
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
    (fun k p _ h => Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF k p
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (spell side (true,l))) h hb)
  rw [← fibre] at member
  exact Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _
      (Tile.Construction.Family.Inventory.mem_fibre.mp member).1
    (Tile.Construction.Orientation.SelectHeader.cbp_not_E side _ hown)

/-- Actual keyed launch direction, not an assumed input convention,
excludes both BF launches; the other two launches have a different namespace. -/
theorem query_keyed_launch_ne (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (parity : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hport : Tile.Construction.Family.SelectKeyedRoute.PortFace d.opposite .launch) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity key ≠
        spell side (true,l) := by
  intro heq
  obtain ⟨⟨value,ht⟩,v,hv⟩ := query_valid side r hr j x hx d l hf
  obtain ⟨form,hpos,hrender⟩ := Grammar.original_lookup l.1 value ht
  rw [hrender,← form.entry_render] at ht
  obtain ⟨a,b,-,ha,hb,hs⟩ := spell_form side l.1 l.2 v form.asEntry form.entry_ok ht hv
  have cut (T : String) (hT : Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity
      key =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++ T)) :
      Tile.Construction.Select.SpellInj.tailL form.asEntry a.toList b.toList = T.toList := by
    have hh := congrArg String.toList (hs.symm.trans (heq.symm.trans hT))
    simp only [String.toList_append] at hh
    rw [← Tile.Construction.Select.SpellInj.tailS_toList]
    exact List.append_cancel_left (List.append_cancel_left hh)
  have hB : (spell side (true,l)).toList[7]? = some 'B' := by
    obtain ⟨rest,hrest⟩ := spell_bf_of_some true side l _ ht v hv
    rw [hrest]
    simp only [String.toList_append,List.append_assoc]
    rw [List.getElem?_append_left (by decide : 7 < ("c43-r1-BF" : String).toList.length)]
    rfl
  cases key with
  | align =>
    cases parity with
    | false =>
      have he := cut (":north[north17[base,lo[o,o:k" ++ ("H.al" ++
          Tile.Construction.Orientation.CertSelNativeProved.fld '3')) (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hc := Grammar.lo_launch_class form l.1 hpos a.toList b.toList [] [] ha.sep
        "H.al" (by decide) (by simpa only [List.append_nil] using he)
      rcases query_five side r j x hx d l hf hc hnot with ⟨rfl,-⟩
      exact (show zp.opposite ≠ zp by decide) hport
    | true =>
      have he := cut ":north[north17[base,lo[e,e:kH.al,3]]]" (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hp := congrArg Grammar.scanParity he
      rw [Grammar.odd_tail_parity] at hp
      have heven : Grammar.scanParity (":north[north17[base,lo[e,e:kH.al,3]]]" : String).toList =
          some false := rfl
      rw [heven] at hp
      cases hp
  | pace =>
    cases parity with
    | false =>
      have he := cut (":north[north17[base,lo[o,o:k" ++ ("H.pa" ++
          Tile.Construction.Orientation.CertSelNativeProved.fld '3')) (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hc := Grammar.lo_launch_class form l.1 hpos a.toList b.toList [] [] ha.sep
        "H.pa" (by decide) (by simpa only [List.append_nil] using he)
      rcases query_five side r j x hx d l hf hc hnot with ⟨rfl,-⟩
      exact (show zp.opposite ≠ zp by decide) hport
    | true =>
      have he := cut ":north[north17[base,lo[e,e:kH.pa,3]]]" (by
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,String.append_assoc]
        rfl)
      have hp := congrArg Grammar.scanParity he
      rw [Grammar.odd_tail_parity] at hp
      have heven : Grammar.scanParity (":north[north17[base,lo[e,e:kH.pa,3]]]" : String).toList =
          some false := rfl
      rw [heven] at hp
      cases hp
  | fup =>
    have hp : (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup).toList[7]? =
        some 'F' := by
      cases parity <;>
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,
              String.toList_append,List.append_assoc]
      all_goals rfl
    have he := congrArg (fun text : String => text.toList[7]?) heq
    rw [hp,hB] at he
    cases he
  | bterm =>
    have hp : (Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .bterm).toList[7]? = some 'n' := by
      cases parity <;>
        simp only [Tile.Construction.Family.SelectKeyedRoute.launchSpell,
            Tile.Construction.Family.SelectKeyedRoute.parityName,
          Bool.not_false,Bool.not_true,Tile.Construction.Seed.RootedNative.str_toString,
              String.toList_append,List.append_assoc]
      all_goals rfl
    have he := congrArg (fun text : String => text.toList[7]?) heq
    rw [hp,hB] at he
    cases he

/-- The complete actual keyed source alternative is excluded on its real
source face, with every source parity, key and route role retained. -/
theorem keyed_receiver_excluded (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (i : Tile.Construction.Family.SelectKeyedRoute.Index)
    (h : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (Tile.Construction.Family.SelectKeyedRoute.sourceTile side i)
          (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) : False := by
  rw [Tile.Construction.Labels.SelExhaustion.σk_opp,Tile.Construction.Frames.Frozen.tile_apply,
      Tile.Construction.Labels.SelExhaustion.σk_symm] at h
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces i.role d.opposite).map
    (Tile.Construction.Family.SelectKeyedRoute.spell side i.parity i.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)) = some _ at h
  obtain ⟨a,ha,hL⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ha
  have heq := Tile.Construction.Frames.Frozen.label_injective _ hL
  by_cases he : p = .launch
  · subst p
    exact query_keyed_launch_ne side r hr j x hx d l hf hnot i.parity i.key
      (Tile.Construction.Family.SelectKeyedRoute.sourceFaces_portFace i.role d.opposite .launch hp)
          heq
  · exact query_keyed_nonlaunch_ne side r hr j x hx d l hf i.parity i.key p he heq

/-- Exact whole-U* incoming fibre for the original arbitrary odd row and
positioned slot. Both directions retain the full numeric/physical tile;
there is no receiver classifier or extra source premise. -/
theorem slot_star_fibre_proof (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) =
      Finset.image (Tile.Construction.Native.SelectClassifier.renderSelect side true)
        ((Tile.Construction.Family.Select.oddData side).elbow.stock.filter fun v => v d.opposite =
            some l) := by
  classical
  apply Finset.ext
  intro u
  constructor
  · intro hu
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp hu
    have hown := star_owning side r hr j x hx d l hf hnot u hstock hface
    rcases Tile.Construction.Native.SelectClassifier.physical_source_inv side u hown with
      ⟨parity,v,hv,rfl⟩ | ⟨i,rfl⟩
    · rw [Tile.Construction.Select.Fibres.render_face_opp] at hface
      obtain ⟨label,hlabel,hL⟩ := Option.map_eq_some_iff.mp hface
      have hspell := Tile.Construction.Frames.Frozen.label_injective _ hL
      cases parity with
      | false =>
        exfalso
        change v ∈ (Tile.Construction.Family.Select.evenData side).stock at hv
        obtain ⟨hTe,hve⟩ := Tile.Construction.Select.StoreSpelling.stock_valid
            (Tile.Construction.Family.Select.evenData side)
          (Tile.Construction.Passes.Out.EvenAlignExclusion.even_stock_valid side) label
              ⟨v,hv,d.opposite,hlabel⟩
        obtain ⟨hTo,hvo⟩ := query_valid side r hr j x hx d l hf
        exact even_odd_spell_ne side label l hTe hve hTo hvo hspell
      | true =>
        change v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock at hv
        have hquery := (Tile.Construction.Family.Select.oddData side).elbow.tile_mem_stock r hr x
            (List.mem_of_getElem? hx)
        have heq := stock_spell_injective side _ v hquery hv d d.opposite l label hf hlabel hspell
        subst label
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hlabel⟩,rfl⟩
    · exact (keyed_receiver_excluded side r hr j x hx d l hf hnot i hface).elim
  · intro hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv,hface⟩ := Finset.mem_filter.mp hv
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨odd_receiver_survives side v hv d l hface,?_⟩
    rw [Tile.Construction.Select.Fibres.render_face_opp,hface]
    rfl

end Tile.Construction.Odd.SlotReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.SlotReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Labels.StringReplaceCertificate in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Select.SpellInj in
theorem solution :
    ∀ (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)),
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) =
      Finset.image (Tile.Construction.Native.SelectClassifier.renderSelect side true)
        ((Tile.Construction.Family.Select.oddData side).elbow.stock.filter fun v => v d.opposite =
            some l) :=
  @Tile.Construction.Odd.SlotReceiver.slot_star_fibre_proof
end
