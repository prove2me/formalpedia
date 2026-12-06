-- Prove2me | solution 1 for Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:59:44.555061+00:00
-- url     : https://prove2.me/submissions/d863b9da-7c11-43b3-afc9-28e7fc78495c

import Definitions.hex_df.hex_56.Def_Tile_Construction_Select_SkipRows
import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
import Theorems.hex_56.hex_84.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_nsTile_keyed
import Theorems.hex_b6.hex_75.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_keyed_not_takePrime
import Definitions.hex_c9.hex_fd.Def_Tile_Construction_Select_Take
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
import Theorems.hex_89.hex_40.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_head_not_takePrime
import Theorems.hex_8f.hex_eb.Thm_Tile_Construction_Take_Classification_outgoing_excl
import Theorems.hex_53.hex_29.Thm_Tile_Construction_Take_Classification_receiver_excl
import Theorems.hex_0b.hex_63.Thm_Tile_Construction_Take_Classification_dispatch_excl
import Theorems.hex_26.hex_bc.Thm_Tile_Construction_Take_Decode_take_tile_prime
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Init.Data.Nat.Basic
import Init.Data.Repr
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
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
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Std.Data.String.ToNat
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.GetElem
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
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
import Batteries.Data.Fin.Lemmas
import Init.Ext
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Filter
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Tactics
import Lean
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

theorem replace_of_oneMatch_raw (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText := by
  obtain ⟨p, q, hpre, hpost, before, after, matchBytes, prefix_eq, suffix_eq⟩ := cert
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos p, .matched p q, .rejected q s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · intro x _ hhi
      apply noMatchRange_sound s pattern hp 0 p.offset.byteIdx before x (Nat.zero_le _)
      exact hhi
    · apply IsValidSearchFrom.matched
      · apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
        simpa using matchBytes
      · apply IsValidSearchFrom.mismatched hpost
        · intro x hlo hhi
          apply noMatchRange_sound s pattern hp q.offset.byteIdx s.utf8ByteSize after x hlo
          simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
        · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [prefix_eq, suffix_eq, String.append_assoc]

/-- One source substitution, stated only through its semantic certificate. -/
theorem replace_of_oneMatch (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText :=
  replace_of_oneMatch_raw s pattern replacement beforeText afterText hp cert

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

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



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

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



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

/-- Raw membership in the binding set. -/
theorem mem_bindingSet (t : TargetTile code) :
    t ∈ bindingSet code hcode t' e ↔
      t ∈ code.tileFinset ∧ Binds code hcode t' e t := by
  simp only [bindingSet, Finset.mem_filter]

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

variable {T : Type*} {code : CanonicalTargetCode 2}

end Tile.Construction.Select.Sites

namespace Tile.Construction.Select.Sites

end Tile.Construction.Select.Sites



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem claim_face (side : Fin 4) (d : Direction 3) :
    claimTile side d =
      (nativeTile .claim ((rot side).symm d)).map (fun g => spell (side,g)) := by
  simp [claimTile, stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    typedFamily, typedTile, Option.map_map, Function.comp_def]

end Tile.Construction.Race.Race55Source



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

-- source: Tile.Construction.Select.TakeSites
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeSites

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex

theorem site_decomp (n k : ℕ) (hk : k < 4 * n * n) :
    ∃ r s' j', 1 ≤ r ∧ r ≤ n ∧ s' < 4 ∧ j' < n ∧ k = 4 * n * (r - 1) + n * s' + j' := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have hq : k / n < 4 * n := (Nat.div_lt_iff_lt_mul hn).2 (by nlinarith)
  have hq4 : k / n / 4 < n := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by linarith)
  refine ⟨k / n / 4 + 1, k / n % 4, k % n, Nat.le_add_left _ _, Nat.succ_le_of_lt hq4,
      Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ hn, ?_⟩
  have h1 := Nat.div_add_mod k n
  have h2 := Nat.div_add_mod (k / n) 4
  rw [Nat.add_sub_cancel]
  calc k = n * (k / n) + k % n := h1.symm
    _ = n * (4 * (k / n / 4) + k / n % 4) + k % n := by rw [h2]
    _ = 4 * n * (k / n / 4) + n * (k / n % 4) + k % n := by ring

end Tile.Construction.Select.TakeSites



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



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

/-- Constructor reduction exposes only the commit face; neither rows nor
stock nor source labels are evaluated. -/
theorem commitTile_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    commitTile d odd bp r zp = some (storeClass odd bp, [r.s, r.t]) := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

/-- The recipe rotates only horizontally, so the actual upward commit
face retains its source store spelling with the fixed frame suffix. -/
theorem renderedCommit_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit d odd bp r zp =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          d)
        (Tile.Construction.Family.SelectSpelling.spell d (odd,
            (storeClass odd bp, [r.s,r.t])))) := by
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  unfold renderedCommit renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply, commitTile_up]
  rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.SelectClassifierSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

/-- Move a bounded source lookup to the list representation without unfolding
an array literal or evaluating its size in the certificate term. -/
theorem template_lookup_of_list (templates : Array (Nat × Bool × String))
    (i : Nat) (value : Nat × Bool × String)
    (h : templates.toList[i]? = some value) : templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

theorem even_template_112 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

theorem even_template_184 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

theorem odd_template_116 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

theorem odd_template_194 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

/-- A store template selects the station array and performs two substitutions.
All arrays remain variables while this control-flow equation is checked. -/
theorem sourceRenderer_store (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (c s t : Nat) (text : String)
    (h : templates[c]? = some (2, false, text)) :
    sourceRenderer templates privateLabels keyNames stationNames (c, [s,t]) =
      (do
        let a ← stationNames[s]?
        let b ← stationNames[t]?
        pure ((text.replace "{0}" a).replace "{1}" b)) := by
  unfold sourceRenderer
  dsimp only
  rw [h]
  rfl

/-- Reduction of the source renderer at the actual four store classes;
state-name lookup stays symbolic and can fail for arbitrary numeric rows. -/
theorem nativeSpell_store_eq (odd bp : Bool) (s t : Nat) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) =
      (do
        let a ← Tile.Construction.Family.SelectSpelling.stationNames[s]?
        let b ← Tile.Construction.Family.SelectSpelling.stationNames[t]?
        pure (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) := by
  have ht : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[storeClass odd bp]? =
      some (2, false, storeTemplate odd bp) := by
    cases odd <;> cases bp
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]")
      exact even_template_112
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]")
      exact even_template_184
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]")
      exact odd_template_116
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]")
      exact odd_template_194
  exact sourceRenderer_store
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates else
                    Tile.Construction.Family.SelectSpelling.evenTemplates)
    (if odd then Tile.Construction.Family.SelectSpelling.oddPrivate else
                    Tile.Construction.Family.SelectSpelling.evenPrivate)
    Tile.Construction.Family.SelectSpelling.keyNames
        Tile.Construction.Family.SelectSpelling.stationNames
    (storeClass odd bp) s t (storeTemplate odd bp) ht

/-- Structural successful store spelling: two source-name witnesses and
exact substitution. The statement keeps the large source array opaque. -/
theorem nativeSpell_store (odd bp : Bool) (s t : Nat) (v : String) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) = some v ↔
      ∃ a, Tile.Construction.Family.SelectSpelling.stationNames[s]? = some a ∧
        ∃ b, Tile.Construction.Family.SelectSpelling.stationNames[t]? = some b ∧
          ((storeTemplate odd bp).replace "{0}" a).replace "{1}" b = v := by
  rw [nativeSpell_store_eq]
  change (Tile.Construction.Family.SelectSpelling.stationNames[s]?.bind fun a =>
    Tile.Construction.Family.SelectSpelling.stationNames[t]?.bind fun b =>
      some (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) = some v ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.SelectClassifierRowNames
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The semantic array and its String image have the same indexed entries. -/
theorem stationNames_get? (i : Nat)
    (hi : i < Tile.Construction.Family.SelectSpelling.stationStateNames.size) :
    Tile.Construction.Family.SelectSpelling.stationNames[i]? =
      some (Tile.Construction.Family.SelectSpelling.stationStateNames[i].text) := by
  simp [Tile.Construction.Family.SelectSpelling.stationNames, hi]

/-- Every SELECT data set has a well-formed transition table. -/
theorem selectData_wf (d : Fin 4) (odd : Bool) : (selectData d odd).WF := by
  fin_cases d <;> cases odd
  · exact BF.data_wf
  · exact BF0o.data_wf
  · exact BF1e.data_wf
  · exact BF1o.data_wf
  · exact BF2e.data_wf
  · exact BF2o.data_wf
  · exact BF3e.data_wf
  · exact BF3o.data_wf

/-- The eight numeric machines index only the generated semantic state array. -/
theorem selectData_n_le (d : Fin 4) (odd : Bool) :
    (selectData d odd).n ≤ Tile.Construction.Family.SelectSpelling.stationStateNames.size := by
  rw [Tile.Construction.Family.SelectSpelling.stationStateNames_size]
  fin_cases d <;> cases odd
  · exact Nat.le_of_eq (show BF.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF0o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF1e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF1o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF2e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF2o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF3e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF3o.data.n = 2904 from rfl)

/-- Every actual SELECT transition row has grammar-valid source and target
state-name lookups. Only the generic table bounds and array map are used. -/
theorem selectData_rowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : RowNames r := by
  have hrow := (Data.mem_rows (selectData d odd) r).mp hr
  have ht : r.t < (selectData d odd).n :=
    ((selectData_wf d odd).opts_prop r.s hrow.1 r.b).2.2 _ hrow.2
  have hs' : r.s < Tile.Construction.Family.SelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le hrow.1 (selectData_n_le d odd)
  have ht' : r.t < Tile.Construction.Family.SelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le ht (selectData_n_le d odd)
  exact ⟨Tile.Construction.Family.SelectSpelling.stationStateNames[r.s],
    Tile.Construction.Family.SelectSpelling.stationStateNames[r.t],
    stationNames_get? r.s hs', stationNames_get? r.t ht'⟩

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Select.SkipRows
section

set_option autoImplicit false

namespace Tile.Construction.Select.SkipRows

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex

open Tile.Construction.Select.TakeSites

section Strings

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  unfold NoByte
  rw [String.toByteArray_append]
  exact NoByteBA.append hx hy

/-- A byte absent from the ten decimal digits is absent from every decimal numeral.
Induction on the digit list `Nat.toDigits_eq_if`; no bound on the number. -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  unfold NoByte
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by norm_num)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by norm_num)))

theorem getElem_of_eq {A B : ByteArray} (h : A = B) (i : ℕ) (hi : i < A.size) :
    A[i] = B[i]'(h ▸ hi) := by
  subst h
  rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Replacing a pattern one of whose bytes is absent from `x` leaves `x` unchanged. -/
theorem replace_of_noByte (x pat r : String) (hpat : pat ≠ "") (hx0 : 0 < x.utf8ByteSize)
    (k : ℕ) (hk : k < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[k] = b)
    (hx : NoByte b x) : x.replace pat r = x := by
  have hlt : x.toSlice.startPos < x.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx0
  have valid : IsValidSearchFrom pat x.toSlice.startPos
      [.rejected x.toSlice.startPos x.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ _ hmatch
      obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
      have hz := hbytes k hk
      have key : x.toSlice.copy.toByteArray = x.toByteArray := by rw [String.copy_toSlice]
      have hq : q.offset.byteIdx + k < x.toSlice.copy.toByteArray.size := by omega
      exact hx _ _ ((getElem_of_eq key _ hq).symm.trans (hz.symm.trans hb))
    · exact .endPos
  rw [replace_of_certificate x pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- One literal substitution between symbolic pieces: if the first pattern byte is
absent from the nonempty prefix `p` and the nonempty suffix `tail`, the only match is
the displayed one. -/
theorem replace_one_of_noByte (p pat tail r : String) (hpat : pat ≠ "")
    (hp0 : 0 < p.utf8ByteSize) (ht0 : 0 < tail.utf8ByteSize)
    (h0 : 0 < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[0] = b)
    (hp : NoByte b p) (ht : NoByte b tail) :
    (p ++ (pat ++ tail)).replace pat r = p ++ r ++ tail := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change p.utf8ByteSize ≤ (p ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < p.utf8ByteSize
    exact hp0
  have hpost : finish < s.endPos := by
    change (p ++ pat).utf8ByteSize < (p ++ (pat ++ tail)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (p ++ pat).toByteArray ++ tail.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmatch
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key0 _ hq')
    rw [ByteArray.getElem_append_left (by simpa using hqi)] at hz'
    exact hp _ _ (hz'.symm.trans hb)
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq _ hmatch
    have hqi : (p ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key1 _ hq')
    rw [ByteArray.getElem_append_right (by simpa using hqi)] at hz'
    exact ht _ _ (hz'.symm.trans hb)
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (p ++ (pat ++ tail)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq, String.append_assoc]

end Strings

section Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Native.CommonSelectSourceDecoder

/-- Every source state name avoids the bytes of `{`, `B` and `U` (the initial bytes of
the placeholders and of the side token `BF0`, and the second byte of `FUP0`). -/
theorem stateName_noByte (s : StateName) (b : UInt8) (hb : b = 123 ∨ b = 66 ∨ b = 85) :
    NoByte b s.text := by
  rcases hb with rfl | rfl | rfl <;> cases s <;>
    first
    | decide
    | exact NoByte.append (by decide)
        (noByte_toString _ (by intro k hk; interval_cases k <;> decide) _)

/-- The first placeholder occurs once in each fixed store template; the replacement
string is arbitrary.  The certificate checks only the four fixed templates. -/
theorem store_first (odd bp : Bool) (a : String) :
    (storeTemplate odd bp).replace "{0}" a =
      "c43-r1-BF0" ++ storeHead odd ++ a ++ (storeMid odd bp ++ ("{1}" ++ storeEnd odd)) := by
  let s := storeTemplate odd bp
  let p : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases odd <;> cases bp <;> decide)
  let q : s.toSlice.Pos := s.toSlice.pos ⟨44⟩ (by cases odd <;> cases bp <;> decide)
  have cert : OneMatchCert s "{0}" (firstBefore odd) (firstAfter odd bp) :=
    ⟨p, q, by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel⟩
  rw [replace_of_oneMatch s "{0}" a (firstBefore odd) (firstAfter odd bp) (by decide) cert]
  have hA : firstAfter odd bp = storeMid odd bp ++ ("{1}" ++ storeEnd odd) := by
    cases odd <;> cases bp <;> decide +kernel
  rw [hA, firstBefore]

/-- The second placeholder, after a state name has been substituted for the first. -/
theorem store_second (odd bp : Bool) (s t : StateName) :
    ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ (storeMid odd bp ++
        ("{1}" ++ storeEnd odd))).replace
        "{1}" t.text =
      "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd := by
  have h0 : 0 < ("c43-r1-BF0" : String).utf8ByteSize := by decide
  have h := replace_one_of_noByte ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp)
    "{1}" (storeEnd odd) t.text (by decide)
    (by simp only [String.utf8ByteSize_append]; omega)
    (by cases odd <;> decide) (by decide) 123 (by decide)
    (NoByte.append (NoByte.append (NoByte.append (by decide) (by cases odd <;> decide +kernel))
      (stateName_noByte s 123 (Or.inl rfl))) (by cases odd <;> cases bp <;> decide +kernel))
    (by cases odd <;> decide +kernel)
  simp only [String.append_assoc] at h ⊢
  exact h

/-- The two side substitutions of `Tile.Construction.Family.SelectSpelling.sideSpell` on a filled
store label: one `BF0` occurrence, no `FUP0` occurrence (no `U` byte). -/
theorem store_side (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    Tile.Construction.Family.SelectSpelling.sideSpell d
        ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
  unfold Tile.Construction.Family.SelectSpelling.sideSpell
  have hsplit : "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++
      storeEnd odd = "c43-r1-" ++ ("BF0" ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" from by decide]
    simp only [String.append_assoc]
  have hB (x : String) (hx : x = storeHead odd ∨ x = storeMid odd bp ∨ x = storeEnd odd)
      (b : UInt8) (hb : b = 66 ∨ b = 85) : NoByte b x := by
    rcases hx with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
      cases odd <;> cases bp <;> decide +kernel
  have hrest (b : UInt8) (hb : b = 66 ∨ b = 85) :
      NoByte b (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
    have hs := stateName_noByte s b (by rcases hb with h | h <;> simp [h])
    have ht := stateName_noByte t b (by rcases hb with h | h <;> simp [h])
    exact NoByte.append (NoByte.append (NoByte.append (NoByte.append
      (hB _ (Or.inl rfl) b hb) hs) (hB _ (Or.inr (Or.inl rfl)) b hb)) ht)
      (hB _ (Or.inr (Or.inr rfl)) b hb)
  have hne : 0 < (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++
      storeEnd odd).utf8ByteSize := by
    have : 0 < (storeEnd odd).utf8ByteSize := by cases odd <;> decide
    simp only [String.utf8ByteSize_append]
    omega
  rw [hsplit, replace_one_of_noByte "c43-r1-" "BF0" _ _ (by decide) (by decide) hne
    (by decide) 66 (by decide) (by decide) (hrest 66 (Or.inl rfl))]
  have hc0 : 0 < ("c43-r1-" : String).utf8ByteSize := by decide
  apply replace_of_noByte _ "FUP0" _ (by decide)
    (by simp only [String.utf8ByteSize_append]; omega) 1 (by decide) 85 (by decide)
  refine NoByte.append (NoByte.append (by decide) (NoByte.append (by decide) ?_))
    (hrest 85 (Or.inr rfl))
  exact noByte_toString _ (by intro k hk; interval_cases k <;> decide) _

/-- The side-substituted filled template is the grammar store label. -/
theorem store_final (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      storeLabel d (if odd then .o else .e) bp s t := by
  unfold storeLabel
  rw [wrap_eq]
  apply String.toList_injective
  cases odd <;> cases bp <;>
    simp [storeHead, storeMid, storeEnd, Tile.Construction.Labels.SourceSpell.lab, stateSpell,
        bitText,
      Tile.Construction.Labels.SourceSpell.Parity.text, String.intercalate_cons_cons,
          String.intercalate_singleton,
      String.toList_append, List.append_assoc]

/-- **Step 3 (the source analysis §3.2).**  If both state indices of a row look up to source
state names, the source spelling of its commit store label (any side, parity and
written bit) is the grammar label `storeLabel`.  The two lookups are the only facts
used about the generated station-name array. -/
theorem renderedCommit_store_spelling_of_rowNames (d : Fin 4) (odd bp : Bool)
    (r : Tile.Construction.Select.Select.Row) {s t : StateName}
    (hs : Tile.Construction.Family.SelectSpelling.stationNames[r.s]? = some s.text)
    (ht : Tile.Construction.Family.SelectSpelling.stationNames[r.t]? = some t.text) :
    Tile.Construction.Family.SelectSpelling.spell d (odd, (storeClass odd bp, [r.s, r.t])) =
      storeLabel d (if odd then .o else .e) bp s t := by
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? odd
      (storeClass odd bp, [r.s, r.t]) =
      some (((storeTemplate odd bp).replace "{0}" s.text).replace "{1}" t.text) :=
    (nativeSpell_store odd bp r.s r.t _).mpr ⟨_, hs, _, ht, rfl⟩
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [hn, Option.getD_some, store_first, store_second, store_side, store_final]

/-- **Step 4a (the source analysis §3.3).**  The rendered commit tile of a row with named states
carries the source write label of its written bit on its upward face. -/
theorem renderedCommit_sourceWrite_of_rowNames (d : Fin 4) (odd bp : Bool)
    (r : Tile.Construction.Select.Select.Row) (hname : RowNames r) :
    SourceWrite d bp (renderedCommit d odd bp r) := by
  obtain ⟨s, t, hs, ht⟩ := hname
  refine ⟨if odd then .o else .e, s, t, ?_⟩
  rw [renderedCommit_up, renderedCommit_store_spelling_of_rowNames d odd bp r hs ht]

end Spelling

end Tile.Construction.Select.SkipRows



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

-- source: Tile.Construction.Select.RowNamesTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.RowNamesTransfer

open Tile.Construction.Select.Select

open Tile.Construction.Native.SelectClassifier (selectData renderedCommit)

/-- Every row in source SELECT data supplies the two names required by the
skip-row decoder, by unfolding the identical lookup predicates. -/
theorem selectData_skipRowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : Tile.Construction.Select.SkipRows.RowNames r := by
  simpa [Tile.Construction.Select.SkipRows.RowNames,
      Tile.Construction.Native.SelectClassifier.RowNames] using
    Tile.Construction.Native.SelectClassifier.selectData_rowNames d odd r hr

end Tile.Construction.Select.RowNamesTransfer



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

-- source: Tile.Construction.Native.CommonRaceSourceDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Native.CommonRaceSourceDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.CommonDecoder

/-- An outer frame does not change the vertical launch query. This checks only
four geometric rotations, not any tile stock or numeric label table. -/
theorem inverse_rot_zp (frame : Fin 4) :
    (Tile.Construction.Race.Race55Source.rot frame).symm Tile.Construction.Race.Race55Source.zp =
        Tile.Construction.Race.Race55Source.zp := by
  fin_cases frame <;> rfl

/-- The native source claim's launch face carries the inner side's climb label. -/
theorem claim_launch (side : Fin 4) :
    Tile.Construction.Race.Race55Source.claimTile side Tile.Construction.Race.Race55Source.zp =
      some (Tile.Construction.Race.Race55Source.spell (side, .climb)) := by
  rw [Tile.Construction.Race.Race55Source.claim_face, inverse_rot_zp]
  rfl

/-- Outer framing adds its suffix once and preserves the source launch face. -/
theorem framedClaim_launch (frame side : Fin 4) :
    framedClaim frame side Tile.Construction.Race.Race55Source.zp =
      some (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
          (side, .climb))) := by
  change (Tile.Construction.Race.Race55Source.claimTile side
    ((Tile.Construction.Race.Race55Source.rot frame).symm
        Tile.Construction.Race.Race55Source.zp)).map (Tile.Construction.Frames.Frozen.label frame) =
        _
  rw [inverse_rot_zp, claim_launch]
  rfl

/-- Constructor spelling agrees with the parser's independently defined lexical
launch grammar. This is a String constructor equation, not a stock bridge. -/
theorem launch_spelling (side : Fin 4) :
    Tile.Construction.Race.Race55Source.spell (side, .climb) =
        RaceClaimSource.spell side .launch := by
  simp [Tile.Construction.Race.Race55Source.spell, Tile.Construction.Race.Race55Source.baseSpell,
      RaceClaimSource.spell,
    RaceClaimSource.stem, RaceClaimSource.sideTag, Tile.Construction.Labels.SourceSpell.side,
    Tile.Construction.Labels.SourceSpell.suffix, Tile.Construction.Labels.SourceSpell.rlab,
        Tile.Construction.Labels.SourceSpell.lab]

/-- The grammar parser recovers the physical gate `frame + side` of either claim port at every
installed frame (bounded normalization of 4 frames × 4 side tags × 2 ports). -/
theorem parse_claim_gate (frame side : Fin 4) (port : RaceClaimSource.Port) :
    RaceClaimSyntax.gateOfLabel
      (Tile.Construction.Frames.Frozen.label frame (RaceClaimSource.spell side port)) =
          some (frame + side) := by
  fin_cases frame <;> fin_cases side <;> cases port <;>
    decide

/-- **The common decoder reads the physical gate `frame + side` of every framed source claim.** -/
theorem sideOf_framedClaim (frame side : Fin 4) :
    sideOf (framedClaim frame side) = some (frame + side) := by
  change (framedClaim frame side Tile.Construction.Race.Race55Source.zp).bind
      RaceClaimSyntax.gateOfLabel = _
  rw [framedClaim_launch]
  change RaceClaimSyntax.gateOfLabel
    (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
        (side, .climb))) = _
  rw [launch_spelling]
  exact parse_claim_gate frame side .launch

end Tile.Construction.Native.CommonRaceSourceDecoder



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

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

/-- Two replacements whose patterns cannot start inside a separating literal
keep it as the stem. -/
theorem lit_two_replace (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : Sep L) :
    Stem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

/-- The side rename keeps a separating stem on every CBP-native entry. -/
theorem cbp_sideSpell_stem (d : Fin 4) (x : String) (hx : CBPNative x) :
    Stem (sideSpell d x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    exact ⟨_, _, by decide, rfl⟩
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    exact lit_two_replace _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

/-- The invalid-code fallback keeps its `~` stem under the side rename. -/
theorem cbp_invalid_stem (d : Fin 4) (n : Nat) :
    Stem (sideSpell d ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- Station branch: under the codebook certificate, every source CBP station
spelling has a separating stem, for every side and every structured label. -/
theorem cbp_spell_stem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    Stem (spell d l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_stem d l.2.1
  | some x => exact cbp_sideSpell_stem d x (cbp_native_class hcb l.1 l.2 x h)

end CBP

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

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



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

-- source: Tile.Construction.Labels.LabelHead
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelHead

open Tile.ATAM Tile.Geometry

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

/-- **A label that is not the SEED centre bond.** -/
theorem NS.ne_seed {l : String} (h : NS l) : l ≠ "SEED:zm" := by
  obtain ⟨p, rest, ⟨hne, hS, -, -⟩, rfl⟩ := h
  intro he
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  have hl := congrArg String.toList he
  rw [String.toList_append, hc] at hl
  have h1 : c = 'S' := by
    have := congrArg List.head? hl
    simpa using this
  apply hS
  rw [hc, h1]
  rfl

/-- The source SEED centre carries `SEED:zm` on `-z`. -/
theorem sourceCentre_zm :
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre Tile.Checker.TreeStock.zm =
        some "SEED:zm" := by
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre
  rw [GlueLift.liftTile_apply]
  have h : Tile.Construction.Family.Seed.centre 15 Tile.Checker.TreeStock.zm =
      some ("SEED:" ++ "zm") := by
    unfold Tile.Construction.Family.Seed.centre Tile.Construction.Family.Seed.tile
    simp only [Tile.Checker.TreeStock.zm, Tile.Checker.TreeStock.xm, Tile.Checker.TreeStock.xp,
      Tile.Checker.TreeStock.ym, Tile.Checker.TreeStock.yp]
    decide
  rw [h]
  decide

end Tile.Construction.Labels.LabelHead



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

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

end Tile.Construction.Family.CodebookPremisesProved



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

-- source: Tile.Construction.Passes.Cbp.Static45
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Static45

theorem cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced

end Tile.Construction.Passes.Cbp.Static45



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

/-- Physical side d uses the actual source index sideIdx d. -/
theorem take_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsTake d k t ↔
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k t :=
          Iff.rfl

theorem pass_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsPass d k t ↔
      Tile.Construction.Native.CommonSelectSourceDecoder.SourceWrite
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) false t := Iff.rfl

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

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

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

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem layout_station :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station =
      Tile.Construction.Select.Sites.station code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_entryCount (side : Fin 4) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entryCount side =
      Tile.Construction.Select.Sites.siteCount code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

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

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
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
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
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
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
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
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

/-- **Entry `c` of a station's written prefix is the written bit of its actual
last-slot ancestor at column `c`.** -/
theorem written_of_column_ancestor {role r : SelectStationRole}
    (hpre : r.trace.writtenPrefix ++ [r.trace.row.bp] <+: role.trace.writtenPrefix) :
    role.trace.writtenPrefix[r.column.val]? = some r.trace.row.bp := by
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left (by simp [writtenPrefix_length]),
    List.getElem?_append_right (le_of_eq (writtenPrefix_length r)),
    writtenPrefix_length, Nat.sub_self]
  rfl

end

end Tile.Construction.Select.Trace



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

-- source: Tile.Construction.Passes.Cbp.TakeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem NSTile.ne_sourceCentre {t : TileType 3 (GluePort String)} (h : NSTile t) :
    t ≠ Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  intro he
  have hz : t Tile.Checker.TreeStock.zm = some "SEED:zm" := by
    rw [he]; exact sourceCentre_zm
  exact (h _ _ hz).ne_seed rfl

theorem nsTile_cbp (side : Fin 4) (odd : Bool) (t : PTile) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_spell_stem
      Tile.Construction.Passes.Cbp.Static45.cbp side (odd, a)).append _

end Tile.Construction.Passes.Cbp.TakeExclusion



end

-- source: Tile.Construction.Invariant.StationCell
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationCell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Take.Address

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

end Tile.Construction.Take.Auth



end

-- source: Tile.Construction.Take.Classification
section

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem exit_extra_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.extraMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.extraMoves, List.mem_singleton] at hm
  subst hm
  exact ⟨nsTile_cbp _ _ _, fun i k => head_not_takePrime _ _ _ i k⟩

theorem exit_return_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.returnMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.returnMoves, List.mem_map] at hm
  obtain ⟨x, -, rfl⟩ := hm
  exact ⟨nsTile_keyed _ _ _ _, fun i k => keyed_not_takePrime _ _ _ _ i k⟩

theorem selectReturn_excl (role : SelectReturnRole) : Excl role.tile := by
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.tile
  unfold SelectReturnRole.moves at hm
  split at hm
  · exact exit_extra_excl role.exit hm
  · exact exit_return_excl role.exit hm

/-- **No registered source tile is the SEED centre.** -/
theorem source_nsTile {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (src : AuthSource code hcode hseed) : NSTile src.move.2 := by
  cases src with
  | receiver context role => exact (receiver_excl hcode hseed context role).1
  | selectStation role choice => exact nsTile_cbp _ _ _
  | selectReturn role choice => exact (selectReturn_excl role).1
  | dispatch role => exact (dispatch_excl role.source role.localMove (List.getElem_mem _)).1
  | outgoing role =>
      exact (outgoing_excl role.frame.turn role.source role.localMove (List.getElem_mem _)).1

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The tile of every nonseed occurrence of an authenticated history is not the SEED centre. -/
theorem occurrence_ne_sourceCentre {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence) :
    (history.placement child).tile ≠
        Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  have htile : (ancestry.registration child).source.move.2 = (history.placement child).tile :=
    congrArg Prod.snd (ancestry.registration child).node_eq
  rw [← htile]
  exact (source_nsTile _).ne_sourceCentre

/-- **(C) No seed-centre birth**, the exact statement consumed by first-decode legality. -/
theorem noSeedCentreBirth : Tile.Construction.Invariant.FirstDecodeLocal.NoSeedCentreBirth code
    hcode hseed := by
  intro finish history raw ancestry child
  change Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseed
      (history.placement child).tile = none
  unfold Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf
  rw [if_neg (occurrence_ne_sourceCentre code hcode hseed ancestry child)]

end Tile.Construction.Take.Classification



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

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

theorem ownRetCd_init (c : ReceiverContext code) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : OwnRetCd c s) : OwnClaim c s := by
  obtain ⟨r,hr,rfl⟩ := hP
  cases r with
  | claim => rfl
  | q6 => exact (hr.elim id id).elim
  | chain => exact h.elim
  | probe => exact h.elim
  | reset => exact h.elim
  | apex => exact h.elim
  | ret => exact h.elim
  | cd => exact h.elim

theorem ownRetCd_edge (c : ReceiverContext code) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : OwnRetCd c t) : OwnClaim c t ∨ OwnRetCd c s := by
  obtain ⟨r,hr,hrole⟩ := hP
  cases hedge with
  | receiver context before after edge =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    cases edge with
    | claim i tip => exact Or.inl rfl
    | claimRet i first => exact Or.inr ⟨.claim,Or.inr trivial,rfl⟩
    | ret i j next => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | retCd i j last first => exact Or.inr ⟨.ret i,Or.inl trivial,rfl⟩
    | cd i j next => exact Or.inr ⟨.cd i,Or.inl trivial,rfl⟩
    | q6 => exact (hr.elim id id).elim
    | q6Column => exact (hr.elim id id).elim
    | q6Chain => exact (hr.elim id id).elim
    | chain => exact (hr.elim id id).elim
    | chainProbe => exact (hr.elim id id).elim
    | probe => exact (hr.elim id id).elim
    | probeReset => exact (hr.elim id id).elim
    | reset => exact (hr.elim id id).elim
    | resetProbe => exact (hr.elim id id).elim
    | probeApex => exact (hr.elim id id).elim
    | apex => exact (hr.elim id id).elim
  | outgoingReceiver before context column index =>
    simp only [AuthSource.receiver.injEq] at hrole
    obtain ⟨rfl,hheq⟩ := hrole
    cases hheq
    exact (hr.elim id id).elim
  | receiverSelect => cases hrole
  | selectStation => cases hrole
  | selectReset => cases hrole
  | selectReturn => cases hrole
  | selectDispatch => cases hrole
  | dispatch => cases hrole
  | dispatchOutgoing => cases hrole
  | outgoing => cases hrole

/-- RET/CD/claim material of a context has an actual claim of that same context. -/
theorem retCd_own_claim {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : IsRetCd r ∨ IsClaim r) :
    ∃ q : history.NonseedOccurrence, (ancestry.registration q).source = .receiver c .claim := by
  obtain ⟨q,-,hq⟩ := exists_ancestor (ownRetCd_init c) (ownRetCd_edge c) ancestry o ⟨r,hr,hreg⟩
  exact ⟨q,hq⟩

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Take.Decode
section

set_option autoImplicit false

namespace Tile.Construction.Take.Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.SourceAncestry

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

/-- The slot-8 tile of an even read-zero SELECT station is its row's rendered
commit tile. -/
theorem choice_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.tile = Tile.Construction.Native.SelectClassifier.renderedCommit role.side false
        role.trace.row.bp
      role.trace.row := by
  have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem role.side
      role.trace.row.bp
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData role.side := by
    rw [hodd]; rfl
  have h8 : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hslot, hD, hb]; exact hget
  have hsrc : role.station.sourceSlot =
      ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    simp only [SelectStationRole.station]
    exact (List.getElem_eq_iff role.slot.isLt).mpr h8
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    Tile.Construction.Native.SelectClassifier.renderedCommit
        Tile.Construction.Native.SelectClassifier.renderSelect
    Tile.Construction.Native.SelectClassifier.commitTile
  rw [hsrc]
  simp only [SelectStationRole.station]
  have key : ∀ o : Bool, o = false →
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (o, l))
            ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) =
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (false, l))
            ((Tile.Construction.Native.SelectClassifier.selectData role.side false).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) := by
    intro o ho
    subst ho
    rfl
  exact key role.odd hodd

theorem row_mem_select (role : SelectStationRole) (hodd : role.odd = false) :
    role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
        false).rows := by
  have key : ∀ o : Bool, o = false →
      role.trace.row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).rows →
      role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
          false).rows := by
    intro o ho h
    subst ho
    exact h
  exact key role.odd hodd role.trace.row_mem

/-- A write-zero slot-8 station carries a PASS of its side. -/
theorem pass_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8)
    (hbp : role.trace.row.bp = false) :
    Tile.Construction.Native.CommonSelectSourceDecoder.SourceWrite role.side false role.tile := by
  rw [choice_tile role hodd hb hslot, hbp]
  exact Tile.Construction.Select.SkipRows.renderedCommit_sourceWrite_of_rowNames role.side false
      false
    role.trace.row (Tile.Construction.Select.RowNamesTransfer.selectData_skipRowNames role.side
        false role.trace.row
      (row_mem_select role hodd))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver claim gates side `2 + side` in the prime decoder. -/
theorem claim_sideOf (context : ReceiverContext code) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).sideOf
        context.claimTile =
      some (2 + context.side) := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]
  change Tile.Construction.Native.CommonDecoder.sideOf
      (Tile.Construction.Native.CommonRaceSourceDecoder.framedClaim 2 context.side) = _
  exact Tile.Construction.Native.CommonRaceSourceDecoder.sideOf_framedClaim 2 context.side

theorem layout_seedOf (τ : TileType 3 (GluePort String)) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf τ =
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf τ := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_entry (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
      (TileType 3 (GluePort String))) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

/-- An exact prime witness in the actual state is a defined representation. -/
theorem represented_of_witness {st : (simulator code hcode hseed).State} {y : Position 2}
    {t : TileType 2 (GluePort code.Label)}
    (w : Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness code hcode hseed st y t) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        y ≠ none := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  intro hnone
  have hdec := w.decode
  change (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
    (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
      (Tile.Construction.Encoding.GridLayout.slice.embed y)) = none at hnone
  rw [hdec] at hnone
  cases hnone

/-- The context's actual claim is at the decoder centre of its block. -/
theorem centre_present {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {q : (SourceHistory.finite placements run).NonseedOccurrence} {context : ReceiverContext code}
    (hq : (ancestry.registration q).source = .receiver context .claim) :
    Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
            some context.claimTile ∧
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          context.claimTile = none := by
  have hqnode := (ancestry.registration q).node_eq
  rw [hq] at hqnode
  have hqpos : context.centre hcode hseed =
      ((SourceHistory.finite placements run).placement q).position := congrArg Prod.fst hqnode
  have hqtile : context.claimTile =
      ((SourceHistory.finite placements run).placement q).tile := congrArg Prod.snd hqnode
  refine ⟨?_, ?_⟩
  · rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_center]
    rw [← Tile.Construction.Intake.ReceiverCube.context_centre (hcode := hcode) (hseed := hseed)
        context,
      hqpos, hqtile]
    exact (SourceHistory.finite placements run).nodeAtFinal q
  · rw [layout_seedOf, hqtile]
    exact Tile.Construction.Take.Classification.noSeedCentreBirth code hcode hseed ancestry q

/-- An actual registered SELECT station is present at its position. -/
theorem station_occupied {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {o : (SourceHistory.finite placements run).NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration o).source = .selectStation role choice) :
    st.1 role.position = some role.tile := by
  have hnode := (ancestry.registration o).node_eq
  rw [hreg] at hnode
  have hp : role.position = ((SourceHistory.finite placements run).placement o).position :=
    congrArg Prod.fst hnode
  have ht : role.tile = ((SourceHistory.finite placements run).placement o).tile :=
    congrArg Prod.snd hnode
  rw [hp, ht]
  exact (SourceHistory.finite placements run).nodeAtFinal o

/-- The PASS station `j` before an actual TAKE at site `k`. -/
theorem pass_present (pass : TakeSitesPassed code hcode)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    {o : (SourceHistory.finite placements run).NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration o).source = .selectStation role choice) (htake : role.IsTake)
    (context : ReceiverContext code)
    (hw : role.word = context.selectWord)
    (hsideIdx : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
        (hodd : role.odd = false)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hz : Tile.Construction.Invariant.FirstDecodeChronology.SiteBitsZero context) {p : Nat}
        {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s)
    (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hcol : role.column.val =
      Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (j : Nat) (hj : j < k) :
    ∃ τ, Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
            (2 + context.side) j) = some τ ∧
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsPass
          (2 + context.side) j τ := by
  have hjk := Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 hj
  have hlenw : role.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
      code.tiles.length := by
    rw [hw]; exact Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length context
  have hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [← hlenw]; exact role.column.isLt
  obtain ⟨a1, r1, c1, hanc1, hreg1, hcol1, hlast1, hw1, hs1, ho1, hf1, hpre1⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry o role choice hreg _
      (by rw [hcol]; exact hjk)
  have hzj := hz j (by omega)
    (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega)
  have hb1 : r1.trace.row.b = false := by
    have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r1)
        (w := context.selectWord.bits) _
      (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits (hw1.trans hw)) hcol1
    rw [List.getElem?_eq_getElem
        (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
      hzj] at this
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
  obtain ⟨a2, r2, c2, hanc2, hreg2, hcol2, hslot2, hw2, hs2, ho2, hf2, -, hrow2⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry a1 r1 c1 hreg1 8 (by omega)
  have hb2 : r2.trace.row.b = false := by
    have := Tile.Construction.Invariant.FirstDecodeChronology.station_read (role := r2)
        (w := context.selectWord.bits) _
      (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
          (hw2.trans (hw1.trans hw)))
      (hcol2.trans hcol1)
    rw [List.getElem?_eq_getElem
        (by rw [Tile.Construction.Invariant.FirstDecodeChronology.selectWord_length]; omega),
      hzj] at this
    exact (Option.some.inj this).symm
  have hodd2 : r2.odd = false := ho2.trans hodd1
  have hloc2 := Tile.Construction.Invariant.StationCell.commit_slot_eight r2 hodd2 hb2 hslot2
  have hm2 : r2.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    rw [hcol2, hcol1]; omega
  have hbp2 : r2.trace.row.bp = false := by
    have hwr := Tile.Construction.Select.Trace.written_of_column_ancestor hpre1
    rw [hcol1, pass role hodd htake p s hEnc j (by rw [hcol]; exact hjk)] at hwr
    rw [hrow2 hodd1 hb1 (le_refl 8)]
    exact (Option.some.inj hwr).symm
  have hpos2 := Tile.Construction.Invariant.StationCell.commit_position hcode hseed context r2
    (hf2.trans (hf1.trans hframe)) hloc2 hm2
  rw [hcol2, hcol1] at hpos2
  refine ⟨r2.tile, ?_, ?_⟩
  · rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station]
    change st.1 (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (Tile.Construction.Invariant.StationCell.commitCell code.tiles.length
            (Tile.Construction.Select.Sites.siteBit code.tiles.length
                (Tile.Construction.Model.Scale.widths code.tiles.length).1 j))))) = _
    rw [← hpos2]
    exact station_occupied ancestry hreg2
  · rw [Tile.Construction.Platform.Construction.pass_iff]
    have hs2' : r2.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) :=
      hs2.trans (hs1.trans hsideIdx)
    rw [← hs2']
    exact pass_tile r2 hodd2 hb2 hslot2 hbp2

/-- **An actual semantic TAKE decodes its sender**, from lane (A)'s input
encoding and the earlier PASS stores. -/
theorem noTakeBeforeDecode_of (enc : CdInputEncoded code hcode hseed)
    (pass : TakeSitesPassed code hcode) :
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed := by
  classical
  intro st placements run raw ancestry materials o role choice hreg htake
  obtain ⟨src, context, index, -, hsrc, hw, hs, hodd, hframe⟩ :=
    select_station_ancestor ancestry o role choice hreg
  obtain ⟨p, s, hEnc⟩ := enc st placements run raw ancestry materials src context index hsrc
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s := by
    rw [hw]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  have hsideIdx : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side) := by
    rw [hs]; rfl
  obtain ⟨k, hk, hcol, t, hcand, -⟩ :=
    Tile.Construction.Invariant.StationTake.station_take_candidate code hcode role hodd htake
        (2 + context.side)
      hsideIdx _ p s hEnc' (2 + context.side)
  have hrecv : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hrecv]
  obtain ⟨q, hq⟩ := Tile.Construction.Progress.CaseClaimNoEntry.retCd_own_claim ancestry hsrc
      (Or.inl trivial)
  obtain ⟨hcentre, hnonseed⟩ := centre_present ancestry hq
  have hbound : k < (Tile.Construction.Platform.Construction.layout code hcode hseed 0
      []).entryCount
      (2 + context.side) := by
    rw [Tile.Construction.Invariant.RootOwnership.layout_entryCount]; exact hk
  have htakePos := Tile.Construction.Take.Address.take_position hcode hseed context role hodd hframe
      htake k hk
    hcol
  have htakePresent : Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      st.1
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station
          (2 + context.side) k) =
        some role.tile := by
    rw [Blocks.extract_apply, Tile.Construction.Invariant.RootOwnership.layout_station, ← htakePos]
    exact station_occupied ancestry hreg
  have htakeClass : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsTake
      (2 + context.side) k
      role.tile := by
    rw [Tile.Construction.Platform.Construction.take_iff, ← hsideIdx]
    exact take_tile_prime role hodd htake k
  have hz := Tile.Construction.Take.Auth.siteBitsZero_of_encodes code hcode context hEnc
  have hpass := fun j : Fin k => pass_present pass ancestry materials hreg htake context hw hsideIdx
    hodd hframe hz hEnc' k hk hcol j.val j.isLt
  have hentry : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry
      (2 + context.side) k
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) st.1
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)) = some t := by
    rw [layout_entry]; exact hcand
  exact represented_of_witness (.commit context.claimTile hcentre hnonseed (2 + context.side) k
    (claim_sideOf context) hbound role.tile htakePresent htakeClass
    (fun j => Classical.choose (hpass j)) (fun j => (Classical.choose_spec (hpass j)).1)
    (fun j => (Classical.choose_spec (hpass j)).2) hentry)

end

end Tile.Construction.Take.Decode



end

-- source: Tile.Construction.Take.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

theorem encF_flag_four (m : Mark) (e t : Bool) : (encF (Sym.flag m e t))[4]? = some t := by
  cases m <;> cases e <;> cases t <;> rfl

theorem selMark_taken {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {r : Option ℕ × Bool}
    (h : selMark tk i m a = some r) : (tk.isSome = true → r.1.isSome = true) ∧
      (r.2 = true → r.1.isSome = true) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> subst h <;> simp

theorem step_taken_some {q : SState} {s : Sym} {a : Act} {s' : Sym} {q' : SState}
    (h : selectStep (fun _ => a) q s = some (s', q')) (hq : q.taken.isSome = true) :
    q'.taken.isSome = true := by
  cases s with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | SEG l =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | flag m e t =>
      by_cases hl : q.live = true
      · simp only [selectStep, hl, ↓reduceIte] at h
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        rw [← he.2]
        exact (selMark_taken hr).1 hq
      · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- The state before a semantic TAKE prefix is untaken. -/
theorem stp_untaken : ∀ {q : SState} {w : List Sym} {i o e : List Bool},
    SemanticTakePrefix q w i o e → q.taken.isSome = false := by
  intro q w i o e h
  induction h with
  | here q s rest a s' q' hk step take =>
      obtain ⟨-, hu, -⟩ := (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
      simpa [sig] using hu
  | next q s rest a s' q' input out events step tail ih =>
      cases hq : q.taken.isSome
      · rfl
      · have := step_taken_some step hq
        rw [ih] at this
        cases this

/-- **A flag read in full before the cut writes its T bit as `0`.** -/
theorem stp_flag_out : ∀ (X : List Sym) (q : SState) (m : Mark) (e : Bool) (Y : List Sym)
    (inp out ev : List Bool),
    SemanticTakePrefix q (X ++ Sym.flag m e false :: Y) inp out ev →
    (bits X).length + 4 < inp.length - 1 →
    out[(bits X).length + 4]? = some false := by
  intro X
  induction X with
  | nil =>
    intro q m e Y inp out ev h hlen
    cases h with
    | here _ _ _ a s' q' hk step take =>
        simp [encF, enc] at hlen
    | next _ _ _ a s' q' input out' events step tail =>
        have hu := stp_untaken tail
        have hs' : (encF s')[4]? = some false := by
          by_cases hl : q.live = true
          · simp only [selectStep, hl, ↓reduceIte] at step
            obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp step
            simp only [Prod.mk.injEq] at he
            have hr2 : r.2 = false := by
              cases h2 : r.2
              · rfl
              · have := (selMark_taken hr).2 h2
                rw [← he.2] at hu
                simp only at hu
                rw [hu] at this
                cases this
            rw [← he.1, encF_flag_four, hr2]
          · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at step
            rw [← step.1, encF_flag_four]
        simp only [bits_nil, List.length_nil, zero_add]
        rw [List.getElem?_append_left (by
          have := Tile.Construction.Take.PrimeRecognition.step_encoding_length _ _ _ _ _ step
          rw [this, Tile.Construction.Select.SiteIndex.encF_flag_len]; norm_num)]
        exact hs'
  | cons x X ih =>
    intro q m e Y inp out ev h hlen
    rw [List.cons_append] at h
    cases h with
    | here _ _ _ a s' q' hk step take =>
        have hx : (encF x).length ≤ (bits (x :: X)).length := by
          rw [bits_cons, List.length_append]; omega
        simp only [List.length_take] at hlen
        omega
    | next _ _ _ a s' q' input out' events step tail =>
        have hlx := Tile.Construction.Take.PrimeRecognition.step_encoding_length _ _ _ _ _ step
        rw [bits_cons, List.length_append] at hlen ⊢
        rw [List.length_append] at hlen
        have := ih q' m e Y input out' events tail (by omega)
        rw [show (encF x).length + (bits X).length + 4 = (encF s').length + ((bits X).length + 4)
          by rw [hlx]; ring]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact this

theorem flagSyms_append (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms₁ ms₂ : List Mark),
      flagSyms L em t i (ms₁ ++ ms₂) = flagSyms L em t i ms₁ ++ flagSyms L em t (i + ms₁.length) ms₂
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms₁, ms₂ => by
      simp only [List.cons_append, flagSyms, List.length_cons]
      rw [flagSyms_append L em t (i + 1) ms₁ ms₂,
        show i + 1 + ms₁.length = i + (ms₁.length + 1) by omega]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- An earlier site bit of the TAKE's own input, read in full, was written `0`. -/
theorem prefix_site_zero (W : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent
        code hcode dig cb probe))
    (hw : ∀ x ∈ cb, x.length = W) (p : ℕ) (s : Fin 4) (inp out ev : List Bool)
    (h : SemanticTakePrefix Tile.Construction.Select.Select.Data.q0
      (render (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
          (selInMarks (p, s)))
      inp out ev)
    (j : ℕ) (hj : j < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hlt : Tile.Construction.Select.Sites.siteBit code.tiles.length W j < inp.length) :
    (true :: out)[Tile.Construction.Select.Sites.siteBit code.tiles.length W j]? = some false := by
  set c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with hc
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  obtain ⟨r, s', j', hr1, hrn, hs', hj', hk⟩ :=
    Tile.Construction.Select.TakeSites.site_decomp code.tiles.length j (by
      unfold Tile.Construction.Select.Sites.siteCount at hj; exact hj)
  set S : Fin 4 := ⟨s', hs'⟩ with hS
  obtain ⟨A, R, hAR, hA⟩ := Tile.Construction.Select.SiteIndex.render_split c hwf W hfr.1 hw
      (selInMarks (p, s)) r
    ⟨hr1, by rw [hn]; exact hrn⟩ S
  have htab : (c.tab r S).length = code.tiles.length := hwf r S hr1 (by rw [hn]; exact hrn)
  have hj'l : j' < (c.tab r S).length := by rw [htab]; exact hj'
  have hpos : Tile.Construction.Select.Sites.siteBit code.tiles.length W j = (bits A).length +
      (6 * j' + 4) + 1 := by
    have hpos0 : 0 < code.tiles.length := by omega
    have hk1 : j / code.tiles.length = 4 * (r - 1) + s' := by
      rw [hk, show 4 * code.tiles.length * (r - 1) + code.tiles.length * s' + j' =
          j' + code.tiles.length * (4 * (r - 1) + s') by ring,
        Nat.add_mul_div_left _ _ hpos0, Nat.div_eq_of_lt hj', zero_add]
    have hk2 : j / (4 * code.tiles.length) = r - 1 := by
      rw [hk, show 4 * code.tiles.length * (r - 1) + code.tiles.length * s' + j' =
          (code.tiles.length * s' + j') + 4 * code.tiles.length * (r - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    unfold Tile.Construction.Select.Sites.siteBit
    rw [hk1, hk2, hA, hn, hk]
    ring
  -- the flag of site `j` in the rendered row
  have hsplit : c.tab r S = (c.tab r S).take j' ++ (c.tab r S)[j'] ::
      (c.tab r S).drop (j' + 1) := by
    conv_lhs => rw [← List.take_append_drop j' (c.tab r S)]
    rw [List.drop_eq_getElem_cons hj'l]
  have hflags : flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) (selInMarks (p, s)).em
      (selInMarks (p, s)).t 0 (c.tab r S) =
      flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none 0
          ((c.tab r S).take j') ++
        Sym.flag (c.tab r S)[j'] false false ::
          flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none (j' + 1)
            ((c.tab r S).drop (j' + 1)) := by
    conv_lhs => rw [hsplit]
    rw [flagSyms_append]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj'l), zero_add, flagSyms,
      selInMarks, reduceCtorEq, decide_false, Bool.and_false]
  rw [hAR, hflags] at h
  simp only [List.append_assoc, List.cons_append] at h
  rw [← List.append_assoc] at h
  have hX : (bits (A ++ flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none 0
      ((c.tab r S).take j'))).length = (bits A).length + 6 * j' := by
    rw [bits_append, List.length_append, len_flagSyms, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj'l)]
  have hout := stp_flag_out _ _ _ _ _ inp out ev h (by rw [hX]; omega)
  rw [hX] at hout
  rw [hpos, List.getElem?_cons_succ, show (bits A).length + (6 * j' + 4) =
    (bits A).length + 6 * j' + 4 by ring]
  exact hout

/-- **`TakeSitesPassed`**: the option path of a semantic TAKE station on an
encoded word wrote `0` at every earlier site bit. -/
theorem takeSitesPassed : Tile.Construction.Take.Decode.TakeSitesPassed code hcode := by
  intro role hodd htake p s hEnc j hj
  obtain ⟨d, hd⟩ : ∃ d, Tile.Construction.Seed.MacroSeedLane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) role.side
  have hside : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx d := hd.symm
  -- the canonical TAKE prefix with the station's own written prefix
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
    have := Tile.Construction.Invariant.StationTake.take_source_keyed role.side role.odd
        role.trace.row.s
      role.trace.row.b role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : Tile.Construction.Select.PrefixEffect.EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
      Tile.Construction.Select.PrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  have hc := (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits p s hEnc
        role.column.val role.trace.row hr
    hbit hk role.trace.writtenPrefix events hpath').mpr htake.2
  -- the TAKE's own site `k` bounds `j`
  obtain ⟨k, hkc, hlen, -⟩ := Tile.Construction.Select.Take.encodes_take_candidate code hcode _ _ p
      s d hEnc
    _ _ _ hc
  have hcol : role.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 k := by
    have : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
        role.column.val + 1 := by
      rw [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
    omega
  have hjk : j < k := by
    by_contra hge
    have := (Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1).monotone (Nat.le_of_not_lt hge)
    omega
  obtain ⟨dig, cb, probe, hfr, hw, -, hsel⟩ := hc
  generalize hI : role.word.bits.take role.column.val ++ [role.trace.row.b] = I at hsel
  generalize hO : role.trace.writtenPrefix ++ [role.trace.row.bp] = O at hsel
  generalize hE : events ++ [Tile.Construction.Select.PrefixEffect.namedTakeB role.trace.row.s
      role.trace.row.b
    role.trace.row.bp role.trace.row.t] = E at hsel
  cases hsel with
  | header inp out ev tail =>
      rw [← render_eq_rowF] at tail
      have hIl : (true :: inp).length = role.column.val + 1 := by
        rw [← hI, List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
      have hz := prefix_site_zero code hcode _ dig cb probe hfr hw p s inp out ev tail j
        (by omega) (by simp only [List.length_cons] at hIl; omega)
      rw [← hO, List.getElem?_append_left
        (by rw [Tile.Construction.Select.Trace.writtenPrefix_length]; exact hj)] at hz
      exact hz

/-- **An actual semantic TAKE decodes its sender**, from lane (A)'s input
encoding alone. -/
theorem noTakeBeforeDecode_of_encoded_proof {hseed : code.seed.length = 1}
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed) :
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed :=
  Tile.Construction.Take.Decode.noTakeBeforeDecode_of enc (takeSitesPassed code hcode)

end Tile.Construction.Take.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Take in
open Tile.Construction.Take.Sites in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Encoding.SideEncoder (Mark) in
open Tile.Construction.Encoding.SelectionAutomaton (Act) in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed) in
open Tile.Construction.Select.PrefixEffect (semanticTake) in
open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix) in
open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms) in
open Tile.Construction.Prefix.Source in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) {hseed : code.seed.length = 1}
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed),
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed :=
  @Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded_proof
end
