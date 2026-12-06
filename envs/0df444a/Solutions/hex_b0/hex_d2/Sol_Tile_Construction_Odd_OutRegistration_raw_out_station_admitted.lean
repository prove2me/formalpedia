-- Prove2me | solution 1 for Tile.Construction.Odd.OutRegistration.raw_out_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:51:28.577421+00:00
-- url     : https://prove2.me/submissions/c6a0e643-3f96-4668-8e02-2010c045a5cd

import Definitions.hex_26.hex_cb.Def_Tile_Construction_Tower_ChoiceCut
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_bd.hex_68.Thm_Tile_Construction_Orientation_SelectFibre_slot_star_fibre
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Theorems.hex_39.hex_12.Thm_Tile_Construction_Odd_CbpRegistration_Elbow_numeric_route
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Theorems.hex_da.hex_d1.Thm_Tile_Construction_Select_ShapeIdx_recv
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
import Theorems.hex_28.hex_4f.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2o
import Theorems.hex_aa.hex_79.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2e
import Theorems.hex_19.hex_87.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0o
import Theorems.hex_9d.hex_e1.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3o
import Theorems.hex_41.hex_cc.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0e
import Theorems.hex_38.hex_3a.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3e
import Theorems.hex_a8.hex_17.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1o
import Theorems.hex_d0.hex_c9.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1e
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_ba.hex_f4.Thm_Tile_Construction_Odd_SlotReceiver_slot_star_fibre
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Init.Core
import Mathlib.Data.List.Chain
import Aesop.Search.Queue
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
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
import Mathlib.Order.RelClasses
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Tactic.Tauto
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

theorem length_delayRow (m : ℕ) (w : List Bool) (hm : m ≤ w.length) :
    (delayRow m w).length = w.length := by
  simp [delayRow, List.length_take]; omega

theorem dropLast_take (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    (w.take k).dropLast = w.take (k - 1) := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- The row that the pass of output `m` reads, with its last bit removed. -/
theorem dropLast_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    (delayRow m w).dropLast = List.replicate m false ++ w.take (w.length - 1 - m) := by
  unfold delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.dropLast_append_of_ne_nil hne, dropLast_take _ _ (by omega)]
  congr 2; omega

/-- One output pass takes the row of output `m` to the row of output `m + 1`. -/
theorem shift_delayRow (m : ℕ) (w : List Bool) (hm : m < w.length) :
    shift (delayRow m w) = delayRow (m + 1) w := by
  unfold shift
  rw [dropLast_delayRow m w hm]
  simp [delayRow, List.replicate_succ]
  omega

/-- Output `m` deposits the input bit `w[L−1−m]`: the column is the word reversed. -/
theorem fallen_bit (w : List Bool) (m : ℕ) (hm : m < w.length) :
    fallen (delayRow m w) = w[w.length - 1 - m]? := by
  unfold fallen delayRow
  have hne : w.take (w.length - m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take] at this; omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?, List.length_take,
    List.getElem?_take]
  rw [if_pos (by omega)]
  congr 1; omega

/-- **Fact 2 (final key).**  If the header bit is `1`, the final test on the row of output
`m < L` fires exactly at `m = L − 1`; no earlier output pass can be final.  The only bit that can
stand before an all-zero prefix at the last station is the header. -/
theorem final_iff (w : List Bool) (hw : w.head? = some true) (m : ℕ) (hm : m < w.length) :
    finalTest (delayRow m w) = true ↔ m = w.length - 1 := by
  unfold finalTest
  rw [dropLast_delayRow m w hm]
  simp only [List.all_append, List.all_replicate, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    obtain ⟨b, w', rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hm
      | cons b w' => exact ⟨b, w', rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hk : (true :: w').length - 1 - m = (w'.length - m - 1) + 1 := by
      simp only [List.length_cons] at hne hm ⊢; omega
    have := h true (by rw [hk, List.take_succ_cons]; simp)
    simp at this
  · intro h
    refine ⟨by cases m <;> simp, ?_⟩
    have : w.length - 1 - m = 0 := by omega
    simp [this]

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

end Tile.Construction.Passes.Delay.Word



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

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem out_cnts (d : Fin 4) (q : OState) (l : List (Bool × Bool)) :
    scan (outStep d) q (l.map fun x => Sym.cnt x.1 x.2) = (l.map fun x => Sym.cnt x.1 x.2, q) :=
  scan_id _ fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rfl

/-- OUT on `CB`: every counter copied, every `S` unstarred, state unchanged. -/
theorem out_cb (d : Fin 4) (q : OState) (ss : Option ℕ) :
    ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
      scan (outStep d) q (cbSyms ss i cb) = (cbSyms none i cb, q)
  | i, [] => by simp [cbSyms]
  | i, x :: cs => by
      simp only [cbSyms]
      exact scan_cons_eq _ (q1 := q) (by simp [outStep])
        (scan_append_eq _ (out_cnts d _ x) (out_cb d q ss (i + 1) cs))

theorem out_flags (d : Fin 4) (K : ℕ) (ins : Bool) (sg : ℕ) (tg : Bool) (L L' : Bool)
    (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark) (ok : Bool),
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (flagSyms L em t i ms) =
        (flagSyms L' none none i ms,
          ⟨K, ins, sg, tg, ok || (tg && ms.any fun x => decide (x ≠ Mark.n))⟩)
  | i, [], ok => by simp [flagSyms]
  | i, x :: ms, ok => by
      simp only [flagSyms]
      have h1 : outStep d ⟨K, ins, sg, tg, ok⟩
          (Sym.flag x (L && decide (em = some i)) (L && decide (t = some i))) =
          (Sym.flag x (L' && decide ((none : Option ℕ) = some i))
            (L' && decide ((none : Option ℕ) = some i)),
            ⟨K, ins, sg, tg, ok || (tg && decide (x ≠ Mark.n))⟩) := by
        simp [outStep]
      rw [scan_cons_eq _ h1 (out_flags d K ins sg tg L L' em t (i + 1) ms _)]
      simp only [List.any_cons, Prod.mk.injEq, OState.mk.injEq, true_and]
      cases ok <;> cases tg <;> simp

theorem out_seg (c : Content) (d : Fin 4) (K a r : ℕ) (live : Option (ℕ × Fin 4))
    (em t : Option ℕ) (s : Fin 4) (i : ℕ) (hi : i = s.val) (tg ok : Bool) :
    scan (outStep d) ⟨K, decide (a = r), i, tg, ok⟩ (segSyms c live em t r s) =
      (segSyms c (some (a, outSide d K)) none none r s,
        ⟨K, decide (a = r), i + 1, decide (some (a, outSide d K) = some (r, s)),
          ok || (decide (some (a, outSide d K) = some (r, s)) &&
            (c.tab r s).any fun x => decide (x ≠ Mark.n))⟩) := by
  have hT : (decide (a = r) && decide (i = turnSeg d K)) =
      decide (some (a, outSide d K) = some (r, s)) := by
    subst hi
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, outSide]
    by_cases h1 : a = r <;> by_cases h2 : s.val = turnSeg d K <;> simp [h1, h2, eq_comm]
  simp only [segSyms]
  refine scan_cons_eq _ ?_ (out_flags d K (decide (a = r)) (i + 1)
    (decide (some (a, outSide d K) = some (r, s))) (decide (live = some (r, s)))
    (decide (some (a, outSide d K) = some (r, s))) em t 0 (c.tab r s) ok)
  simp [outStep, hT]

theorem out_rec (c : Content) (d : Fin 4) (K a r : ℕ) (mk : Marks) (hdag : mk.bdag = some a)
    (ins : Bool) (sg : ℕ) (tg ok : Bool) :
    ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recSyms c mk r) =
        (recSyms c (outMarksK d K a) r, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (a = r) && (c.tab a (outSide d K)).any fun x =>
            decide (x ≠ Mark.n))) := by
  have hB : outStep d ⟨K, ins, sg, tg, ok⟩
      (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))) =
      (Sym.B (decide ((none : Option ℕ) = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨K, decide (a = r), 0, false, ok⟩) := by
    simp [outStep, hdag]
  have S0 := out_seg c d K a r mk.live mk.em mk.t 0 0 rfl false ok
  refine ⟨_, scan_cons_eq _ hB (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ S0
    (out_seg c d K a r mk.live mk.em mk.t 1 (0 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 2 (0 + 1 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 3 (0 + 1 + 1 + 1) rfl _ _)),
    rfl, ?_⟩
  simp only
  generalize outSide d K = sd
  by_cases har : a = r
  · subst har
    fin_cases sd <;> cases ok <;> simp
  · simp [har]

theorem out_recs (c : Content) (d : Fin 4) (K a : ℕ) (mk : Marks) (hdag : mk.bdag = some a) :
    ∀ (k r : ℕ) (ins : Bool) (sg : ℕ) (tg ok : Bool), ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recsFrom c mk r k) =
        (recsFrom c (outMarksK d K a) r k, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (r ≤ a ∧ a < r + k) &&
          (c.tab a (outSide d K)).any fun x => decide (x ≠ Mark.n)))
  | 0, r, ins, sg, tg, ok => by
      refine ⟨⟨K, ins, sg, tg, ok⟩, by simp [recsFrom], rfl, ?_⟩
      rw [decide_eq_false (show ¬ (r ≤ a ∧ a < r + 0) by omega)]
      simp
  | k + 1, r, ins, sg, tg, ok => by
      obtain ⟨q1, h1, hd1, ho1⟩ := out_rec c d K a r mk hdag ins sg tg ok
      obtain ⟨q2, h2, hd2, ho2⟩ := out_recs c d K a mk hdag k (r + 1) q1.insel q1.seg
        q1.tgt q1.ok
      refine ⟨q2, ?_, hd2, ?_⟩
      · have hq1 : q1 = ⟨K, q1.insel, q1.seg, q1.tgt, q1.ok⟩ := by
          cases q1; simp_all
        rw [hq1] at h1
        simp only [recsFrom]
        exact scan_append_eq _ h1 h2
      · rw [ho2, ho1]
        by_cases h1 : a = r
        · subst h1; simp
        · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
          · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
          · simp only [h1, decide_false, Bool.false_and, Bool.or_false]
            have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
            simp [h2, h3]
            all_goals (intro hra hak; exfalso; omega)

/-- **One OUT_k pass** (ROUND3 6.10 as amended by R4 X-5; `b2.py` `out`).  On
any word whose `B†` is on record `a` (`1 ≤ a ≤ n`), whatever its other marks,
the OUT pass of the driver for winner side `d` produces the word with `LIVE` on
segment `turnSeg d k` of record `a`, `SEG` on every other segment, and no
`S*`, `B*`, `B†`, EM or T; it exposes `LIFT` exactly when that segment has a
takeable flag and `HALT` otherwise.  The star of `CB_k` is placed afterwards by
`LIFT_1` (`lift1_pass`). -/
theorem out_pass (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ c.n)
    (hdag : mk.bdag = some a) :
    outPass d (render c mk) =
      (render c (outMarks d c a),
        if (c.tab a (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
        then Key.LIFT else Key.HALT) := by
  set K := digVal c.dig with hK
  set A := (c.tab a (outSide d K)).any (fun x => decide (x ≠ Mark.n)) with hA
  have hD : scan (outStep d) ⟨0, false, 0, false, false⟩ [Sym.D c.dig.1, Sym.D c.dig.2] =
      ([Sym.D c.dig.1, Sym.D c.dig.2], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep, hK, digVal]
  have hcbS := out_cb d ⟨K, false, 0, false, false⟩ mk.sstar 0 c.cb
  have hS1 : scan (outStep d) ⟨K, false, 0, false, false⟩ [Sym.S false] =
      ([Sym.S false], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep]
  have hB0 : outStep d ⟨K, false, 0, false, false⟩
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) =
      (Sym.B (decide ((none : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        ⟨K, false, 0, false, false⟩) := by
    simp [outStep, hdag, show a ≠ 0 by omega]
  obtain ⟨q', hrecs, hd', ho'⟩ := out_recs c d K a mk hdag c.n 1 false 0 false false
  have hq' : q' = ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ := by
    cases q'
    simp only at hd' ho'
    simp [hd', ho', hA, show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]
  rw [hq'] at hrecs
  have hpost : scan (outStep d) ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ (postSyms c) =
      (postSyms c, ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) :=
    scan_id _ fun x hx => by
      simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> rfl
  have hall := scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ hD hcbS) hS1)
    (scan_cons_eq _ hB0 hrecs)) hpost
  have hall' : scan (outStep d) ⟨0, false, 0, false, false⟩ (render c mk) =
      (render c (outMarks d c a), ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) := hall
  simp only [outPass, hall', outKey]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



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

-- source: Tile.Construction.Passes.Choice
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace DeclRun

variable {S : System d Label}

end DeclRun

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem origin_one : D.origin 1 = D.shift := by
  funext i
  simp [origin, Position.translate]

theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
      simp only [origin, Position.translate_apply, ih]
      push_cast
      ring

@[simp] theorem stations_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.stations s (σ :: w) = (s, σ, w) :: D.stations (D.step s σ) w := rfl

theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (p q : Position d)
    (hq : E.lo ≤ q E.axis ∧ q E.axis ≤ E.hi)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q = p) :
    j = 1 ∧ q E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
      Position.translate (D.origin j) q.1.1 ≠ q'.1.1 := by
  intro j hj s σ s' σ' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj q'.1.1 q.1.1 (E.extent s σ q hq)
    (E.extent s' σ' q' hq') heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' σ' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
      ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1 := by
  intro j hj s σ s' σ' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj (D.exit s' σ' true).1 q.1.1 (E.extent s σ q hq)
    (E.exit_extent s' σ' hlive) heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' σ' hlive hlo

end Driver

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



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

/-- `selIndex` is exact at every tile. -/
theorem exactAt_selIndex (S : System 3 Label) (hS : S.glue = physics) (u : PTile) :
    ExactAt S (selIndex S) u := by
  intro o
  ext v
  rw [mem_incomingTiles]
  cases hu : u o with
  | none =>
      simp [indexedIncoming, hu, GluePhysics.interactionLaw, GluePhysics.bond]
  | some L =>
      rw [mem_indexedIncoming S hS u o L hu]
      simp only [hS, GluePhysics.interactionLaw, GluePhysics.bond_pos_iff, physics]
      constructor
      · rintro ⟨hv, hvo⟩
        exact ⟨hv, L, hvo, rfl, zero_lt_one⟩
      · rintro ⟨hv, L', h1, h2, -⟩
        cases h2
        exact ⟨hv, h1⟩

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

theorem emptyB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (d : Direction 3) (κ : Kind) (h : D.emptyB d κ = true) (r : Row) :
    indexedIncoming S (selIndex S) (D.tile κ r) d = ∅ := by
  unfold emptyB at h
  cases hf : κ.face d with
  | none =>
      have hu : D.tile κ r d = none := by rw [tile_apply, hf]; rfl
      simp [indexedIncoming, hu]
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true ] at h
      obtain ⟨⟨⟨hc, hnl⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r d = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ d _ hu]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hv hvo
      have hnl' : ¬ (d.opposite = zp ∧ c = D.launchClass) := by
        rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
      rcases D.fibre_cases S hfor hC v hv d.opposite c _ hvo hc hnl' with
        ⟨r', -, x, -, -, hsite, -⟩ | ⟨-, hdir⟩
      · have hk := hsites _ hsite
        simp at hk
      · exact hextra hdir

theorem othersB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3)
    (h : D.othersB occ p κ o = true) (r : Row) :
    ∀ e, e ≠ o → nbr p e ∈ occ.toFinset ∨
      indexedIncoming S (selIndex S) (D.tile κ r) e = ∅ := by
  intro e he
  have hh := List.all_eq_true.mp h e (mem_directions e)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with (hh | hh) | hh
  · exact absurd hh he
  · exact Or.inl (List.mem_toFinset.mpr hh)
  · exact Or.inr (D.emptyB_sound S hS hfor hC e κ hh r)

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

theorem zm_eq_opposite_zp : zp.opposite = zm := rfl

theorem ym_eq_opposite_yp : yp.opposite = ym := rfl

theorem exitLUB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitLUB κ = true) (r : Row)
    (hmem : D.luTile r.t ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) zp = {D.luTile r.t} := by
  unfold exitLUB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hf, hc⟩, hsites⟩, hextra⟩, hlu⟩, hclosed⟩ := h
  have hu : D.tile κ r zp = some (D.launchClass, [r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ zp _ hu, Finset.mem_singleton, zm_eq_opposite_zp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv zm D.launchClass _ hvo hc hnl with
      ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
    · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
      rw [hk] at hA' ⊢
      rw [hlu] at hA'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
      subst hA'
      unfold luTile
      apply D.closedB_sound D.luKind [Sel.s] hclosed
      simpa [evalSel] using hvals
    · exact absurd hdir hextra
  · rintro rfl
    refine ⟨hmem, ?_⟩
    unfold luTile
    rw [tile_apply, hlu]
    rfl

theorem exitHeadB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitHeadB κ = true) (r : Row)
    (hlive : D.keyOf r.t ∈ D.liveKeys) (hextras : ∀ v ∈ D.extras, v ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) yp = {D.head (D.keyOf r.t)} := by
  unfold exitHeadB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hf, hc⟩, hsites⟩, hheads⟩ := h
  have hk := hheads _ hlive
  have hu : D.tile κ r yp = some (D.resetClass, [D.keyOf r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ yp _ hu, Finset.mem_singleton, ym_eq_opposite_yp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv ym D.resetClass _ hvo hc hnl with
      ⟨r', -, x, -, -, hsite, -⟩ | ⟨hve, -⟩
    · exact absurd rfl (hsites _ hsite)
    · have hmemf : v ∈ D.extras.filter
          fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) :=
        List.mem_filter.mpr ⟨hve, by simpa using hvo⟩
      rw [hk] at hmemf
      simpa using hmemf
  · rintro rfl
    have hmemf : D.head (D.keyOf r.t) ∈
        D.extras.filter fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) := by
      rw [hk]; simp
    obtain ⟨hve, hvo⟩ := List.mem_filter.mp hmemf
    exact ⟨hextras _ hve, by simpa using hvo⟩

theorem routeB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp final : Bool) (r : Row) (hr : r ∈ D.rows)
    (hb : r.b = b) (hbp : r.bp = bp) (alt : Option PTile)
    (hstock : D.stock ⊆ S.tileSet)
    (hmemc : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet)
    (hexit : final = true → D.keyOf r.t ∈ D.liveKeys)
    (hlu : final = false → D.luTile r.t ∈ S.tileSet) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, D.tile x.2.1 r ∈ S.tileSet) →
      (∀ x ∈ l, x.2.2 = Mode.choice →
        Entry.tiles ((x.1, D.tile x.2.1 r), alt) = D.choiceTiles r.s b) →
      D.routeB b bp final occ l = true → ∀ last, l.getLast? = some last →
      RouteOKC S (selIndex S) occ.toFinset
        (l.map (D.slotEntry r alt) ++ [(D.exitMove final last.1 r, none)]) := by
  intro l
  induction l with
  | nil => intro occ _ _ h; simp [routeB] at h
  | cons x rest ih =>
      intro occ hmem hopt h last hlast
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hfresh, hexitB⟩, hothers⟩ := h
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, RouteOKC,
            and_true]
          refine ⟨if final then yp else zp, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases final <;> rfl
          · cases final <;> simpa [exitMove, slotEntry] using hfresh
          · cases final with
            | false =>
                rw [if_neg (by decide)] at hexitB
                exact D.exitLUB_sound S hS hfor hC x.2.1 hexitB r (hlu rfl)
            | true =>
                rw [if_pos rfl] at hexitB
                exact D.exitHeadB_sound S hS hfor hC x.2.1 hexitB r (hexit rfl)
                  (fun v hv => hstock ((D.mem_stock v).2 (Or.inr hv)))
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
      | cons y rest' =>
          have hlast' : (y :: rest').getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨hpos, hfresh⟩, hrecv⟩, hothers⟩, hrest⟩ := h
          simp only [List.map_cons, List.cons_append, RouteOKC]
          refine ⟨⟨routeDirection x.1 y.1, hpos, ?_, ?_, ?_⟩, ?_⟩
          · simpa [slotEntry] using hfresh
          · show indexedIncoming S (selIndex S) (D.tile x.2.1 r) _ =
              Entry.tiles (D.slotEntry r alt y)
            cases hm : y.2.2 with
            | plain =>
                rw [hm, Bool.or_eq_true] at hrecv
                have hy := hmem y (by simp)
                rcases hrecv with hrecv | hrecv
                · rw [D.uniqueB_sound S hS hfor hC _ x.2.1 y.2.1 hrecv r hy]
                  simp [slotEntry, hm, Entry.tiles]
                · rw [D.uniqueRowB_sound S hS hfor hC hfun b bp _ x.2.1 y.2.1 hrecv r hr hb hbp hy]
                  simp [slotEntry, hm, Entry.tiles]
            | choice =>
                rw [hm] at hrecv
                rw [D.choiceB_sound S hS hfor hC b _ x.2.1 hrecv r hr hmemc]
                have := hopt y (by simp) hm
                rw [show D.slotEntry r alt y = ((y.1, D.tile y.2.1 r), alt) by
                  simp [slotEntry, hm]]
                exact this.symm
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
          · have := ih (x.1 :: occ) (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              (fun z hz => hopt z (List.mem_cons_of_mem _ hz)) hrest last hlast'
            simpa [List.toFinset_cons, slotEntry] using this

end Data

end Tile.Construction.Select.Select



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

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

theorem WF.slot_mem_stock (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) :
    D.tile x.2.1 (D.rowOf s b a) ∈ D.stock :=
  D.tile_mem_stock _ (hW.rowOf_mem s hs b a) x hx

/-- The entry set of the choice cell is the set of option tiles. -/
theorem WF.choice_tiles (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) (hc : x.2.2 = Mode.choice) :
    Entry.tiles ((x.1, D.tile x.2.1 (D.rowOf s b a)), D.altOf s b a) = D.choiceTiles s b := by
  have hk : x.2.1 = D.choiceKind b (D.pick s b a).1 := by
    have := List.all_eq_true.mp (hW.choice b (D.pick s b a).1) x hx
    simpa [hc] using this
  rw [hk]
  unfold choiceTiles altOf rowOf pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩
  · rw [ho]; cases a <;> simp [Entry.tiles]
  · rw [ho]
    cases a <;> simp [Entry.tiles] <;> exact Finset.pair_comm _ _

theorem driver_step_val (hW : D.WF) (s : Fin D.n) (σ : Bool × Bool) :
    (D.driver.step s σ).val = (D.pick s σ.1 σ.2).2 := by
  show (if h : (D.pick s σ.1 σ.2).2 < D.n then (⟨_, h⟩ : Fin D.n) else s).val = _
  rw [dif_pos (hW.pick_lt s s.isLt σ.1 σ.2)]

theorem carried_union_parent (b final : Bool) :
    ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0} : Finset (Position 3)) =
      (occList b final).toFinset := by
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, occList,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  tauto

theorem template_positions (s : Fin D.n) (σ : Bool × Bool) :
    ((D.driver.template s σ).map fun e => e.1.1) =
      (D.slots σ.1 (D.pick s σ.1 σ.2).1).map Prod.fst := by
  show ((D.slots σ.1 _).map (D.slotEntry _ _)).map (fun e => e.1.1) = _
  rw [List.map_map]
  rfl

/-- **The SELECT driver owes only its checked shapes.**  In every
temperature-one system containing the stock whose other tiles are foreign,
every obligation of the generic pass theorem with declared choices holds. -/
theorem driver_obligations (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S) :
    D.driver.Obligations S (selIndex S) where
  head_first := by
    intro s σ
    show ((D.slots σ.1 _).map (D.slotEntry _ _)).head? = some ((pos (-1) 1 1, D.luTile s), none)
    rw [List.head?_map, hW.head]
    simp [slotEntry, hW.tile_lu, rowOf]
  nodup := by
    intro s σ final _
    rw [template_positions]
    show ((D.slots σ.1 _).map Prod.fst ++ [(D.exitMove final (pos 31 1 0) _).1]).Nodup
    rw [exitMove_fst]
    exact hW.nodup _ _ _
  route := by
    intro s σ final hlive
    obtain ⟨b, a⟩ := σ
    have hs := s.isLt
    have hr := hW.rowOf_mem s hs b a
    have hroute := D.routeB_sound S hS hfor (D.complete_of_completeB hW.complete)
      hW.optsFun_prop b (D.pick s b a).1 final (D.rowOf s b a) hr rfl rfl (D.altOf s b a) hstock
      (by
        intro o' ho'
        apply hstock
        have hr' : (⟨s, b, o'.1, o'.2⟩ : Row) ∈ D.rows := (D.mem_rows _).2 ⟨hs, ho'⟩
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (hW.choiceMem b o'.1)
        have := D.tile_mem_stock _ hr' x hx
        simp only [decide_eq_true_eq] at hxk
        rwa [hxk] at this)
      (by
        intro hf
        have := hlive hf
        simpa [driver, rowOf] using this)
      (by
        intro _
        apply hstock
        exact hW.luTile_mem _ (hW.pick_lt s hs b a))
      (D.slots b (D.pick s b a).1) (occList b final)
      (fun x hx => hstock (hW.slot_mem_stock s hs b a x hx))
      (fun x hx hc => hW.choice_tiles s hs b a x hx hc)
      (hW.routes b (D.pick s b a).1 final)
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots b (D.pick s b a).1).getLast? = some last := by
      have := hW.last b (D.pick s b a).1
      cases h : (D.slots b (D.pick s b a).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last b (D.pick s b a).1
      rw [hlast] at this
      simpa using this
    have h := hroute last hlast
    rw [hlastpos] at h
    show RouteOKC S (selIndex S) ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0}) _
    rw [carried_union_parent]
    exact h
  exit_nonfinal := by
    intro s σ σ'
    show (pos (-1) 1 1, D.luTile (D.driver.step s σ).val) =
      (Position.translate (pos (-32) 0 0) (nbr (pos 31 1 0) zp), D.luTile (D.pick s σ.1 σ.2).2)
    rw [driver_step_val hW]
    congr 1
    decide
  parent_produced := by
    intro s σ σ' final p hp
    simp only [driver, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? = some last := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      cases h : (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      rw [hlast] at this
      simpa using this
    refine ⟨D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) last,
      List.mem_map.mpr ⟨last, List.mem_of_getLast? hlast, rfl⟩, ?_⟩
    show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) last.1
    rw [hlastpos]
    decide
  separated := (selectExtent hW).separated
  exit_separated := (selectExtent hW).exit_separated
  exact := fun _ _ _ _ => exactAt_selIndex S hS _

end Data

end Tile.Construction.Select.Select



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

theorem withTable_extras : (D.withTable kt ot).extras = D.extras := rfl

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

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Select.OutTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem turnSeg_lt (d : Fin 4) (k : ℕ) : turnSeg d k < 4 := Nat.mod_lt _ (by norm_num)

/-- The clamp is a bisimulation of `outStep`: same output symbol. -/
theorem outStep_normO_fst (d : Fin 4) (q : OState) (s : Sym) :
    (outStep d (normO q) s).1 = (outStep d q s).1 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp [outStep, normO, hm, h4, hs]
  | _ => simp [outStep, normO]

/-- The clamp is a bisimulation of `outStep`: same clamped state. -/
theorem outStep_normO_snd (d : Fin 4) (q : OState) (s : Sym) :
    normO (outStep d (normO q) s).2 = normO (outStep d q s).2 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp only [outStep, normO, hm, h4, hs, OState.mk.injEq, decide_false, Bool.and_false,
          true_and, and_true]
        omega
  | B st dg => simp [outStep, normO]
  | _ => simp only [outStep, normO, OState.mk.injEq, true_and, and_true]; omega

theorem outStepN_eq (d : Fin 4) (n : ℕ) (q : OState) (s : Sym) :
    outStepN d (n, normO q) s =
      ((outStep d q s).1, (n + (if isD s then 1 else 0), normO (outStep d q s).2)) := by
  cases s with
  | E => simp [outStepN, outStep, isD]
  | _ => simp only [outStepN]; rw [outStep_normO_fst, outStep_normO_snd]

/-- **The finite scan computes `outStep`**: output, digit count, and the
clamped state. -/
theorem scan_outStepN (d : Fin 4) : ∀ (w : List Sym) (n : ℕ) (q : OState),
    scan (outStepN d) (n, normO q) w =
      ((scan (outStep d) q w).1, (n + w.countP isD, normO (scan (outStep d) q w).2))
  | [], n, q => by simp [scan]
  | s :: w, n, q => by
      have ih := scan_outStepN d w (n + (if isD s then 1 else 0)) (outStep d q s).2
      rw [scan_cons_eq (outStepN d) (outStepN_eq d n q s) ih]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show n + (if isD s then 1 else 0) + w.countP isD = n + (s :: w).countP isD
      rw [List.countP_cons]
      generalize (if isD s = true then 1 else 0) = k
      omega

theorem normO_oq0 : normO oq0 = oq0 := rfl

/-- **At most two digits make an admissible OUT run.** -/
theorem admRun_out (d : Fin 4) : ∀ (w : List Sym) (g : ℕ × OState),
    g.1 + w.countP isD ≤ 2 → AdmRun (outStepN d) outAdm g w
  | [], _, _ => trivial
  | s :: w, g, h => by
      simp only [List.countP_cons] at h
      cases s with
      | D x =>
          simp only [isD, if_true] at h
          exact ⟨by simp [outAdm]; omega, admRun_out d w _ (by simp [outStepN, isD]; omega)⟩
      | E => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩
      | _ => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩

theorem isD_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).countP isD = 0
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      simp only [cbSyms, List.countP_cons, List.countP_append, isD_cbSyms ss (i + 1) cs]
      simp [isD, List.countP_map, Function.comp_def]

theorem isD_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ), (recsFrom c mk r k).countP isD = 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons,
          isD_recsFrom c mk k (r + 1)]
      have : (segsOf c mk.live mk.em mk.t r).countP isD = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, isD]
      simp [this, isD]

/-- **A carried word has exactly two digits.** -/
theorem countP_isD_render (c : Content) (mk : Marks) : (rowF c mk).countP isD = 2 := by
  simp only [rowF, preSyms, List.countP_append, List.countP_cons, isD_cbSyms, isD_recsFrom,
    List.countP_nil]
  simp [isD, List.countP_map, Function.comp_def]

/-- **Every carried word is an admissible OUT run.** -/
theorem admRun_rowF_out (d : Fin 4) (c : Content) (mk : Marks) :
    AdmRun (outStepN d) outAdm oq0N (rowF c mk) :=
  admRun_out d _ _ (by rw [countP_isD_render]; rfl)

/-- Every symbol of a carried word without `S*` is in the OUT alphabet. -/
theorem rowF_out (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ outAlphabet := by
  apply rowF_mem outAlphabet c mk hs
  · intro x; cases x <;> simp [outAlphabet]
  · intro x hx; simp [outAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [outAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [outAlphabet]
    | flag m e t => simp [outAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

namespace BFOutTable

variable (T : BFOutTable)

/-- **The table computes `outPass`** on the whole carried word: the written
bits, and the reset key matched against `kidOut`. -/
theorem out_table (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    (T.base.data.tableScan T.outStart ((true, false) :: bitsF (render c mk))).2 =
        true :: (outPass T.side (render c mk)).1.flatMap encF ∧
      T.base.data.keyOK (kidOut T.keyBterm) (outPass T.side (render c mk)).2
        (T.base.data.keyOf (Data.tableRun T.base.data T.outStart
          ((true, false) :: bitsF (render c mk)))) = true := by
  rw [render_eq_rowF]
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.base.data (outStepN T.side) outAdm outAlphabet
    T.out_scan T.out_end T.out_header (fun _ => rfl) (rowF c mk) (rowF_out c mk hs) hph hfin
    (admRun_rowF_out T.side c mk)
  have hsc := scan_outStepN T.side (rowF c mk ++ [Sym.E]) 0 oq0
  rw [normO_oq0] at hsc
  have hsc' : scan (outStepN T.side) oq0N (rowF c mk ++ [Sym.E]) = _ := hsc
  rw [hsc'] at hw hk
  exact ⟨hw, hk⟩

end BFOutTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

end Tile.Construction.Passes.Delay.StageGeometry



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

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)

theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem evenData_extras : ∀ i : Fin 4, (evenData i).extras = BF.data.extras
  | 0 => rfl
  | 1 => BF1e.extras_eq
  | 2 => BF2e.extras_eq
  | 3 => BF3e.extras_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.Decoder
section

set_option autoImplicit false

namespace Tile.Construction.Select.Decoder

open Tile.ATAM Tile.Construction.Select.Select

/-- Skipping a nonmatching prefix commutes with dropping that prefix.
This is an induction on the recursive elbow rewrite, independent of any
particular SELECT family or list length. -/
theorem elbowSlots_drop_of_skips {n : Nat} {slots : List Slot}
    (h : SkipsStore n slots) :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots).drop n =
      Tile.Construction.Passes.Cbp.Elbow.elbowSlots (slots.drop n) := by
  induction h with
  | zero slots => rfl
  | step a b c rest n noMatch tail ih =>
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch]
      simpa only [Bool.false_eq_true, if_false, List.drop_succ_cons] using ih

/-- After the eight unchanged source slots, the head is the commit cell at
`(0,-1,0)`, with the store bond moved by `saKind` and choice mode retained. -/
theorem odd_elbow_commit_head (d : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.oddData d).elbow.slots false bp).drop 8).head? =
      some (pos 0 (-1) 0,
        Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
            d).choiceKind false bp),
        Mode.choice) := by
  change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots
    ((Tile.Construction.Family.Select.oddData d).slots false bp)).drop 8).head? = _
  rw [elbowSlots_drop_of_skips (odd_source_skips_commit_prefix d bp)]
  fin_cases d <;> cases bp <;> rfl

/-- The transformed choice slot belongs to the source elbow shape, without
stock lookup, well-formedness assumptions, or a carried decoder premise. -/
theorem odd_elbow_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0,
      Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
          d).choiceKind false bp),
      Mode.choice) : Slot) ∈
        (Tile.Construction.Family.Select.oddData d).elbow.slots false bp := by
  exact List.mem_of_mem_drop
    (List.mem_of_mem_head? (odd_elbow_commit_head d bp))

end Tile.Construction.Select.Decoder



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The read-zero odd constructor really occurs in the elbowed source shape. -/
theorem odd_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0, commitKind d true bp, Mode.choice) : Slot) ∈
      (Tile.Construction.Family.Select.oddData d).elbow.slots false bp :=
  Tile.Construction.Select.Decoder.odd_elbow_commit_mem d bp

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The final gate is reached from directly below, before its upward exit. -/
theorem final_suffix (ph : Nat) :
    ∃ pre, points ph true false true =
      pre ++ [(45,depositOffset ph+4,-1),(45,depositOffset ph+4,0)] := by
  rw [points,polyline_cleanCorners]
  have hy : depositOffset ph + 1 + 3 = depositOffset ph + 4 := by omega
  dsimp [corners,repairedExcursionCorners,excursionCorners,translate]
  simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  simp only [translate,polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
  norm_num [axisSegment]
  simp only [show List.range 6 = List.range 5 ++ [5] from List.range_succ,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  norm_num
  simp only [← List.cons_append,← List.append_assoc]
  simp only [hy]
  exact ⟨_,rfl⟩

theorem final_boundary_faces_distinct (ph : Nat) :
    toward (45,depositOffset ph+4,0) (45,depositOffset ph+4,-1) ≠
      Tile.Checker.TreeStock.zp := by
  have hm : depositOffset ph+4 ≠ depositOffset ph+4-1 := by omega
  simp [toward,hm,Tile.Checker.TreeStock.zm,Tile.Checker.TreeStock.zp]

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

theorem even_station_length (b bp : Bool) :
    (polyline (stationCorners false b bp)).length = if b then 124 else 128 := by
  cases b <;> cases bp <;> decide +kernel

/-- **An even shape has `128` slots reading `0`, `124` reading `1`.** -/
theorem even_length (b bp : Bool) : (BF.data.slots b bp).length = if b then 124 else 128 := by
  have h := congrArg List.length (even_points b bp)
  rw [List.length_map] at h
  rw [h]
  exact even_station_length b bp

end Tile.Construction.Select.SlotGeometry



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

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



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

theorem render_face (s : PTile) (d : Direction 3) :
    renderSelect k false s (σk k d) =
      (s d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem srcSys_obligations (T : BFSelectTable) :
    T.base.data.driver.Obligations (srcSys T) (selIndex (srcSys T)) :=
  T.base.data.driver_obligations T.base.wf (srcSys T) rfl (subset_refl _)
    (fun v hv => Or.inl hv)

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

/-- Every actual option is chosen by one of the two driver acts. This is a
structural consequence of the existing one-or-two-options WF theorem. -/
theorem pick_exists (D : Data) (hW : D.WF) (s : Nat) (hs : s < D.n)
    (b : Bool) (o : Bool × Nat) (ho : o ∈ D.opts s b) :
    ∃ a : Bool, D.pick s b a = o := by
  rcases hW.opts_cases s hs b with ⟨o₀, hopt⟩ | ⟨o₀, o₁, hopt⟩
  · have heq : o = o₀ := by simpa only [hopt, List.mem_singleton] using ho
    subst o
    exact ⟨false, by simp [Data.pick, hopt]⟩
  · have heq : o = o₀ ∨ o = o₁ := by
      simpa [hopt] using ho
    rcases heq with rfl | rfl
    · exact ⟨false, by simp [Data.pick, hopt]⟩
    · exact ⟨true, by simp [Data.pick, hopt]⟩

/-- Reindex an arbitrary actual row through the installed driver's rowOf.
There is no uniqueness assertion: duplicated choices need not be identified. -/
theorem rowOf_exists (D : Data) (hW : D.WF) (r : Row) (hr : r ∈ D.rows) :
    ∃ a : Bool, D.rowOf r.s r.b a = r := by
  obtain ⟨hs, ho⟩ := (D.mem_rows r).mp hr
  obtain ⟨a, ha⟩ := pick_exists D hW r.s hs r.b (r.bp, r.t) ho
  refine ⟨a, ?_⟩
  unfold Data.rowOf
  rw [ha]

namespace Occurrence

variable {D : Data}

theorem slot_mem (o : Occurrence D) : o.slot ∈ D.slots o.row.b o.row.bp :=
  List.mem_of_getElem? o.slot_at

theorem source_mem (o : Occurrence D) : o.sourceTile ∈ D.stock :=
  D.tile_mem_stock o.row o.row_mem o.slot o.slot_mem

end Occurrence

/-- Exact source coverage: all actual station occurrences, plus the actual
extras. This does not remove the extras or replace them with a closure premise. -/
theorem stock_coverage (D : Data) (v : PTile) :
    v ∈ D.stock ↔ (∃ o : Occurrence D, v = o.sourceTile) ∨ v ∈ D.extras := by
  constructor
  · intro hv
    rcases (D.mem_stock v).mp hv with ⟨r, hr, x, hx, hvx⟩ | he
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact Or.inl ⟨⟨r, hr, j, x, hj⟩, hvx⟩
    · exact Or.inr he
  · rintro (⟨o, rfl⟩ | he)
    · exact o.source_mem
    · exact (D.mem_stock v).mpr (Or.inr he)

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Select.BondGraph
section

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)

open Tile.Construction.Native.SelectClassifier (installedData)

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- The length is that of the station polyline
(`Tile.Construction.Select.SlotGeometry.even_length`). -/
theorem shape_length (i : Fin 4) (b bp : Bool) :
    ((installedData i false).slots b bp).length = shapeLen b := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_length b bp

/-- The last slot: `(31,1,0)`, class `37` with value `key` on `+y`, class `5` with value `t`
on `+z`. -/
theorem last_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[shapeLen b - 1]?).map
        (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) =
      some (pos 31 1 0, some (37, [Sel.key]), some (5, [Sel.t])) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Select.BondGraph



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

/-- Four data constructors, without reducing any option list or source stock. -/
theorem tab_installed (k : Fin 4) :
    (tab k).base.data = installedData k false := by
  fin_cases k <;> rfl

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

theorem extraAll_eq (i : Fin 4) : extraAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : extraAll (Tile.Construction.Family.Select.evenData i) =
      extraAll Tile.Construction.Select.Select.BF.data := by
    unfold extraAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

theorem launchAll_eq (i : Fin 4) : launchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h : launchAll (Tile.Construction.Family.Select.evenData i) =
      launchAll Tile.Construction.Select.Select.BF.data := by
    unfold launchAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The final two source points determine the incoming face without
searching a rendered path. -/
theorem last_geometry (a : Params) (pre : List Pt) (u v : Pt)
    (hx : newPoints a = pre ++ [u,v]) :
    point (newPoints a) (lastIndex a) = v ∧
    prior (newPoints a) Tile.Construction.Passes.Delay.DepositRepairGeometry.producer
        (lastIndex a) = u := by
  have hlen : (newPoints a).length = pre.length+2 := by simp [hx]
  have hi : (lastIndex a).val = pre.length+1 := by dsimp [lastIndex]; omega
  constructor
  · simp [point,hx,hi,List.getElem_append]
  · simp [prior,point,hx,hi,List.getElem_append]

/-- The final declared boundary output survives the serial input priority. -/
theorem newTile_last_output (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (hne : newInputFace a (lastIndex a) ≠ d) :
    newTile a j (lastIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j d) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  have hlast : ¬ (lastIndex a).val+1 < (newPoints a).length := by
    dsimp [lastIndex]
    omega
  have hraw : newTaggedTile a (lastIndex a) d =
      some (Tile.Construction.Family.F0DelayTagged.taggedSpell l) := by
    simp only [newTaggedTile,serialPort,if_neg hne.symm,newOutput,dif_neg hlast,
      hf,Option.map_some,ite_true]
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,hraw,Option.map_some]
  rfl

theorem final_last_geometry (a : Params) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    point (newPoints a) (lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) ∧
    newInputFace a (lastIndex a) ≠ zp := by
  obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.DepositRepairGeometry.final_suffix ph
  have hx : newPoints a = pre ++
      [(45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,-1),
       (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.final_boundary_faces_distinct ph

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

end Tile.Construction.Passes.Delay.DepositRepairContacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes mem_shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- No extra receives a non-boundary glued face. -/
theorem recv_extra (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    (t : PTile) (ht : t ∈ (Tile.Construction.Family.Select.evenData i).extras) :
    (t f.opposite).map (fun x => canon x.1) ≠ some (canon c) := by
  have h := Tile.Construction.Select.ShapeFacts.extraAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.extraAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or, List.all_eq_true] at h3
  simpa using h3 t ht

theorem no_ym37 (i : Fin 4) {bb bp : Bool} {j : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some z) : cls z.2.1 ym ≠
        some 37 := by
  have h := Tile.Construction.Select.ShapeFacts.launchAll_eq i
  unfold launchAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 (bb, bp) (mem_shapes bb bp) (z, j) (mem_zipIdx hz)
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h1
  exact h1.2

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem OutputPath.append {D : Data} {s u t : Nat} {i₁ i₂ o₁ o₂ : List Bool}
    (h₁ : OutputPath D s i₁ o₁ u) (h₂ : OutputPath D u i₂ o₂ t) :
    OutputPath D s (i₁ ++ i₂) (o₁ ++ o₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) t r hr hs hb hk (ih h₂)

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

theorem opts_eq (h : SameMachine D D') (s : Nat) (b : Bool) : D.opts s b = D'.opts s b := by
  unfold Data.opts; rw [h.opt_eq]

theorem pick_eq (h : SameMachine D D') (s : Nat) (b a : Bool) : D.pick s b a = D'.pick s b a := by
  unfold Data.pick; rw [h.opts_eq]

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Orientation.SelectSourceContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSourceContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Orientation.SelectOccurrence Tile.Construction.Orientation.SelectInput

open Tile.Construction.Select.ShapeFacts (boundary cls)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A rendered symbolic face retains its canonical source class. -/
theorem class_of_tile_face (D : Data) (kind : Kind) (r : Row)
    (e : Direction 3) (l : Label) (h : D.tile kind r e = some l) :
    cls kind e = some (Tile.Construction.Select.Fibres.canon l.1) := by
  change (kind.face e).map _ = some l at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  rw [cls, hg]
  exact congrArg (fun L : Label => some (Tile.Construction.Select.Fibres.canon L.1)) he

/-- Reindex the actual source lookup at the existing shape theorem's data. -/
theorem even_slot_at {k : Fin 4} (o : EvenOccurrence k) :
    ((Tile.Construction.Family.Select.evenData k).slots o.row.b o.row.bp)[o.index]? =
        some o.slot := by
  rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data k]
  exact o.slot_at

/-- Exact actual label on the last source slot's head exit. -/
theorem last_yp {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index = Tile.Construction.Select.BondGraph.shapeLen o.row.b - 1) :
    o.sourceTile yp = some (37, [(tab k).base.data.keyOf o.row.t]) := by
  have hh := Tile.Construction.Select.BondGraph.last_launch k o.row.b o.row.bp
  rw [← Tile.Construction.Orientation.SelectInput.tab_installed k, ← hj, o.slot_at] at hh
  have hp : o.slot.2.1.fyp = some (37, [Sel.key]) :=
    congrArg (fun p => p.2.1) (Option.some.inj hh)
  change o.slot.2.1.fyp.map (fun f =>
    (f.1, f.2.map (evalSel (tab k).base.data.keyOf o.row))) = _
  rw [hp] <;> rfl

end Tile.Construction.Orientation.SelectSourceContact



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

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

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

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

end Tile.Construction.Passes.Delay.Generation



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

-- source: Tile.Construction.Passes.Out.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem outTable_fact (side : Fin 4) (odd : Bool) : OutPrefixEffectFact (outTable side odd) := by
  fin_cases side <;> cases odd
  exacts [Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_0o,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_1e,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_1o,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2o,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_3e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o]

theorem outTable_side (side : Fin 4) (odd : Bool) : (outTable side odd).side = side := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_start (side : Fin 4) (odd : Bool) : (outTable side odd).outStart = 1 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_key (side : Fin 4) (odd : Bool) : (outTable side odd).keyBterm = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (outTable side odd).base.data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem split_last (W : List Bool) (col : Nat) (h : col + 1 = W.length) :
    W = W.take col ++ [W[col]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop col W]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- The deterministic scan of a carried word is active from `H.out`. -/
theorem word_active (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ActiveRun (outTable side odd).base.data 1 (true :: bits (render c mk)) := by
  have h := (outTable_fact side odd).word_active c hc mk hs
  rw [outTable_start] at h
  exact h

/-- The deterministic scan of a carried word: `outPass side` and its key. -/
theorem word_table (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).2 =
        true :: (outPass side (render c mk)).1.flatMap encF ∧
      (outTable side odd).base.data.keyOK (kidOut 3) (outPass side (render c mk)).2
        ((outTable side odd).base.data.keyOf
          ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).1) =
        true := by
  obtain ⟨hw, hk⟩ := (outTable side odd).out_table c hc mk hs
  rw [outTable_start, outTable_side, bitsF_eq_lift] at hw
  rw [outTable_start, outTable_side, outTable_key, bitsF_eq_lift] at hk
  rw [← Data.tableScan_fst] at hk
  exact ⟨hw, hk⟩

end Tile.Construction.Passes.Out.Word



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

/-- The root's chosen record `a = chosen + 1` is a record: `1 ≤ a ≤ n`. -/
theorem chosen_range (ρ : Root) : 1 ≤ ρ.chosen.val + 1 ∧ ρ.chosen.val + 1 ≤ ρ.content.n :=
  ⟨Nat.succ_pos _, ρ.chosen.isLt⟩

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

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

end

end Tile.Construction.Invariant.ParentPresent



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

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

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

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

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

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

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

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.ChoiceCut
section

set_option autoImplicit false

namespace Tile.Construction.Tower.ChoiceCut

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

theorem any_of_take (xs : List Slot) (n : Nat)
    (hit : (xs.take n).any isChoice = true) : xs.any isChoice = true := by
  calc
    xs.any isChoice = ((xs.take n) ++ xs.drop n).any isChoice := by
      rw [List.take_append_drop]
    _ = true := by simp only [List.any_append,hit,Bool.true_or]

/-- Only six original slots are reduced: the read-one choice is index 5
for each original even/odd side and each written bit. -/
theorem read_one_short_prefix (side : Fin 4) (odd written : Bool) :
    (((if odd then Tile.Construction.Family.Select.oddData side else
                    Tile.Construction.Family.Select.evenData side).slots
      true written).take 6).any isChoice = true := by
  fin_cases side <;> cases odd <;> cases written <;> rfl

/-- The geometric/kind elbow rewrite retains every slot's mode. -/
theorem elbow_any_choice (xs : List Slot) :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).any isChoice = xs.any isChoice := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b tail₂ =>
          cases tail₂ with
          | nil => rfl
          | cons c rest =>
              by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
              · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_pos hit]
                rfl
              · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots,if_neg hit]
                change (isChoice a ||
                  (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest)).any isChoice) =
                  (isChoice a || (b :: c :: rest).any isChoice)
                exact congrArg (fun q : Bool => isChoice a || q) ih

/-- Every actual installed shape contains a choice mode. Read-zero reuses
the existing installed commit facts; read-one uses only its short prefix. -/
theorem cbp_slots_any_choice (side : Fin 4) (odd read written : Bool) :
    ((cbpData side odd).slots read written).any isChoice = true := by
  cases read with
  | false =>
      apply List.any_eq_true.mpr
      cases odd with
      | false =>
          refine ⟨(Tile.Construction.Select.Select.pos 0 (-1) 0,
            Tile.Construction.Native.SelectClassifier.commitKind side false written,Mode.choice),?_,
                rfl⟩
          exact List.mem_of_getElem?
            (Tile.Construction.Native.SelectClassifier.even_commit_getElem side written)
      | true =>
          exact ⟨_,Tile.Construction.Native.SelectClassifier.odd_commit_mem side written,rfl⟩
  | true =>
      cases odd with
      | false =>
          exact any_of_take _ 6 (read_one_short_prefix side false written)
      | true =>
          change (Tile.Construction.Passes.Cbp.Elbow.elbowSlots
              ((Tile.Construction.Family.Select.oddData side).slots true written)).any
            isChoice = true
          rw [elbow_any_choice]
          exact any_of_take _ 6 (read_one_short_prefix side true written)

theorem last_cut_choice (xs : List Slot) (i : Nat)
    (last : i+1 = xs.length) (hit : xs.any isChoice = true) :
    (xs.take (i+1)).any isChoice = true := by
  rw [last,List.take_length]
  exact hit

theorem outStation_moves_length (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (turn : Fin 4) :
    ((SourcePiece.outStation word side odd column trace).moves turn).length =
      ((cbpData side odd).slots trace.row.b trace.row.bp).length := by
  simp only [SourcePiece.moves,List.length_map]

theorem outStation_last_cut (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (turn : Fin 4) (i : Nat)
    (last : i+1 = ((SourcePiece.outStation word side odd column trace).moves turn).length) :
    (SourcePiece.outStation word side odd column trace).choiceReached i = true := by
  exact last_cut_choice _ _ (last.trans (outStation_moves_length word side odd column trace turn))
    (cbp_slots_any_choice side odd trace.row.b trace.row.bp)

theorem outgoing_last_choice (r : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (column : Fin word.bits.length)
    (trace : OutColumn side odd word.bits column)
    (station : r.source = .outStation word side odd column trace)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.choice.isSome = true := by
  have cut := outStation_last_cut word side odd column trace r.frame.turn r.index.val
    (by simpa only [station] using last)
  exact r.choice_eq.trans (by simpa only [station] using cut)

end Tile.Construction.Tower.ChoiceCut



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

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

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

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Orientation.SelectContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Labels.SelExhaustion Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.SelectOccurrence

open Tile.Construction.Orientation.SelectSourceContact Tile.Construction.Orientation.SelectFibre

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The exact source incoming set provides a stock witness and a matching
source face. The already proved source-index exactness is used symbolically. -/
theorem source_incoming_faces (k : Fin 4) (t v : PTile) (d : Direction 3)
    (l : Label) (ht : t d = some l)
    (hv : v ∈ incomingTiles (srcSys (tab k)) t d) :
    v ∈ (tab k).base.data.stock ∧ v d.opposite = some l := by
  have hi : v ∈ indexedIncoming (srcSys (tab k)) (selIndex (srcSys (tab k))) t d := by
    rw [exactAt_selIndex (srcSys (tab k)) rfl t d]
    exact hv
  exact (mem_indexedIncoming (srcSys (tab k)) rfl t d l ht v).mp hi

end Tile.Construction.Orientation.SelectContact



end

-- source: Tile.Construction.Orientation.SelectExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

/-- Projection of the literal extras constructor of each installed frame.
No row, shape, physical stock or generated catalogue is evaluated. -/
theorem extras_eq (k : Fin 4) :
    (tab k).base.data.extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, Tile.Construction.Select.Select.mk]

theorem source_input (key : Key) : sourceHead key ym = some (37, [keyCode key]) := rfl

/-- Every nonblank actual extra is one of the four semantic heads. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.extras) (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

end Tile.Construction.Orientation.SelectExtras



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Chain.FactsOfEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Chain.FactsOfEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Transport.SenderPrime Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The chain facts carry `O_at` and `OutExited`. -/
theorem O_of_chainFacts (hgeo : ReceiverGeometry code hcode hseed) {ρ : Root} {bay : ℕ}
    {x : Occurrence}
    (h : (chainFacts hgeo).O ρ bay x) :
    ∃ b : Fin 3, b.val = bay ∧ O_at code hcode hseed ρ b x ∧ OutExited ρ b x := h

end

end Tile.Construction.Chain.FactsOfEnvelope



end

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

end

end Tile.Construction.Labels.SenderOutputs



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

open Classical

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
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

variable (T : Tower raw n)

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

end Prefix

end

end Tile.Construction.Tower.Ancestry



end

-- source: Tile.Construction.Tower.Outputs
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

open Tile.Construction.Tower.Ancestry Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Classical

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

section Complete

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end Complete

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **`S4TowerEnvelope`** (review the source analysis §7.3, output (iv) on the tower): every
outgoing occurrence registered in the tower carries the root-indexed envelope of some root and
bay. -/
theorem outgoingEnvelopeB (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (hs : (T.1 p hp).source = .outgoing before) :
    ∃ (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3),
      Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed root bay before := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source = .outgoing before := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨ρ, bay, -, -, -, -, -, -, hO⟩ :=
    Tile.Construction.Labels.SenderOutputs.outgoing_O
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) (ancT raw n T)
      _ before hreg
  obtain ⟨b, -, hb, -⟩ := Tile.Construction.Chain.FactsOfEnvelope.O_of_chainFacts
    (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed) hO
  exact ⟨ρ, b, hb⟩

end Tower

end

end Tile.Construction.Tower.Outputs



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Intake.HandoffEntryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.HandoffEntryGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem entry_of_lift_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (hcontext : after.source.context = ⟨word,.lift1 parity⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem entry_of_copy_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
    (hcontext : after.source.context = ⟨word,.copy parity pass mode⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem bterm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {side : Fin 4} {odd : Bool} {exit : OutExit word side odd}
    (hsource : before.source = .bterm word side odd exit)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_lift_context after _ _ htarget.1.symm hfirst

theorem lift_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
    {key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey}
    {live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key}
    (hsource : before.source = .lift1 word parity key live)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem copy_zero_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val = 0)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hpass,if_true,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem column_zero_of_producer {L c : Nat} (hc : c < L)
    (h : Position.translate (columnOrigin L c) (pos (-1) 1 0) = pos (-1) 1 0) : c = 0 := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc] at h
  have hx := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at hx
  omega

theorem terminal_producer_ne {L : Nat} {x y z : Int} (hL : 0 < L)
    (h : Position.translate (columnOrigin L (L-1)) (pos x y z) = pos (-1) 1 0)
    (hx : 0 ≤ x) : False := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)] at h
  have he := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at he
  omega

/-- At the first move, the literal source producer determines an actual run entry. -/
theorem entry_of_producer (after : Occurrence) (hfirst : after.index.val = 0)
    (hproducer : after.source.producer = pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp only [SourcePiece.producer] at hproducer <;>
    simp only [SourcePiece.context] at hne <;> simp only [IsEntry]
  all_goals try simp only [cbpStationOrigin_eq] at hproducer
  all_goals first
    | exact hfirst
    | (refine ⟨?_,hfirst⟩; apply column_zero_of_producer _ hproducer; omega)
    | exact (terminal_producer_ne (List.length_pos_iff.mpr hne) hproducer (by omega)).elim

theorem frame_place_inj (frame : NativeFrame) {u v : Position 3}
    (h : frame.place u = frame.place v) : u = v := by
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow frame.turn.val)
  exact add_left_cancel h

/-- A handoff gate at the shifted entry producer enters the next run. -/
theorem entry_of_handoff_gate (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (shift : Position 3) (hframe : after.frame = before.frame.shift shift)
    (hgate : before.localMove.1 = shift + pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_producer after hfirst
  have hpos := hsuccessor.position
  change before.frame.place before.localMove.1 = after.frame.place after.predecessorLocal at hpos
  simp only [Occurrence.predecessorLocal,dif_pos hfirst] at hpos
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place,hgate] at hpos
  exact (add_left_cancel (frame_place_inj _ hpos)).symm

/-- All outgoing TDN route handoffs enter column zero of the next run. -/
theorem tdn_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 12} {parity : Bool}
    (hsource : before.source = .tdnRoute word pass parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget
    · simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
      exact htarget.2.symm
    · simp at htarget
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := Tile.Construction.Tower.PredSeams.tdnRoute_last word pass parity
      before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

/-- The last TDM route move is the same gate used by the TDN route body. -/
theorem tdmRoute_last (word : WordVersion) (pass : Fin 3) (mode parity : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdmRoute word pass mode parity).moves j).getLast? =
      some (pos (-1) 18 (-7),t) := by
  obtain ⟨en,hen,hc,-⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (tdmRouteSpell pass mode parity)) en.t),?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Tdn.RouteJ.routeBody,List.getLast?_map]
  rw [Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
    (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ (by rw [List.getLast?_map,hen]; rfl))]
  simp only [Option.map_some,Tile.Construction.Passes.Tdn.RouteJ.mvS,hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero,add_zero]
  rfl

/-- Both continuing and final TDM route handoffs enter the next run. -/
theorem tdm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 3} {mode parity : Bool}
    (hsource : before.source = .tdmRoute word pass mode parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := tdmRoute_last word pass mode parity before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem last_of_position {β : Type} {xs : List (Position 3 × β)} {p : Position 3}
    (h : (xs.map Prod.fst).getLast? = some p) : ∃ t, xs.getLast? = some (p,t) := by
  rw [List.getLast?_map] at h
  cases hx : xs.getLast? with
  | none => simp only [hx,Option.map_none,reduceCtorEq] at h
  | some m =>
      simp only [hx,Option.map_some,Option.some.injEq] at h
      exact ⟨m.2,congrArg some (Prod.ext h rfl)⟩

/-- The TRAVEL keyed return ends at its gate for every word length. -/
theorem travelRoute_last (word : WordVersion) (parity :
    Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (j : Fin 4) :
    ∃ t, ((SourcePiece.travelRoute word parity mode key live).moves j).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
      0))).map
      Prod.fst).getLast? = some (pos (-1) 18 0) := by decide +kernel
  have hbody : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,List.map_append,List.getLast?_append,
        hhead,Option.some_or]
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove,List.map_cons]
  exact Tile.Construction.Tower.PredSeams.getLast?_append_of [_] _ hbody

/-- Every TRAVEL keyed-route handoff enters the target run. -/
theorem travel_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
        {mode : Tile.Construction.Travel.TrvKey.Mode}
    {key : Tile.Construction.Travel.TrvKey.Key}
    {live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)}
    (hsource : before.source = .travelRoute word parity mode key live)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 0) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,travelReceiver] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0) hframe
  obtain ⟨t,ht⟩ := travelRoute_last word parity mode key live before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem getLast?_cons_of {α : Type} (a : α) (xs : List α) {m : α}
    (h : xs.getLast? = some m) : (a :: xs).getLast? = some m :=
  Tile.Construction.Tower.PredSeams.getLast?_append_of [a] xs h

theorem shearGo_last_position (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    ∀ (a b m : Tile.Construction.Passes.Lift.Lft1Shear.Move), b.1 =
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted a).1 →
      (a :: xs).getLast? = some m →
      ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearGo a b xs).getLast? =
        some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  induction xs with
  | nil =>
      intro a b m hb hm
      simp only [List.getLast?_singleton,Option.some.injEq] at hm
      subst m
      exact ⟨b.2,congrArg some (Prod.ext hb rfl)⟩
  | cons c xs ih =>
      intro a b m hb hm
      have hm' : (c :: xs).getLast? = some m := by
        simpa only [List.getLast?_cons_cons] using hm
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
      split
      · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
          (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a true) true) m rfl hm'
        exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ ht)⟩
      · split
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
            (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
                (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a false) false) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
              ht)⟩
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.shifted c) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ ht⟩

theorem shearMoves_last_position {xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move}
    {m : Tile.Construction.Passes.Lift.Lft1Shear.Move} (h : xs.getLast? = some m) :
    ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs).getLast? =
      some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  cases xs with
  | nil => simp at h
  | cons a xs => exact shearGo_last_position xs a (Tile.Construction.Passes.Lift.Lft1Shear.shifted
                  a) m rfl h

theorem setLastLaunch_positions (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (launch : String) :
    (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch).map Prod.fst =
        xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs => exact congrArg (List.cons a.1) ih

/-- COPY's source-order shear preserves its final gate and adds the upper-level offset. -/
theorem copy_last (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.copy word parity pass mode).moves j).getLast? =
      some (pos (-1) 18 7,t) := by
  have hhead : ((Tile.Construction.Passes.Lift.Lft1Route.headPiece parity .D).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    cases parity <;> decide +kernel
  have hroute : ((Tile.Construction.Passes.Lift.Lft1Route.routePieceN parity .D
      word.bits.length).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,List.map_append,
        List.getLast?_append,hhead,Option.some_or]
  have hordered : ((Tile.Construction.Passes.Lift.CopyFamily.orderedPass parity pass mode
      word.bits).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass,List.map_append,
        setLastLaunch_positions,List.getLast?_append,
      List.map_map,Function.comp_def]
    rw [hroute]
    rfl
  obtain ⟨t,ht⟩ := last_of_position hordered
  obtain ⟨u,hu⟩ := shearMoves_last_position ht
  refine ⟨plainTile j u,?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Lift.CopyFamily.shearedPass,
      List.getLast?_map,hu,Option.map_some]
  congr 1

/-- The second COPY pass enters TRAVEL in the shifted upper frame. -/
theorem copy_one_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val ≠ 0)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 7) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,if_neg hpass,Option.some.injEq,HandoffTarget.outgoing.injEq]
        at htarget
    exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 7) hframe
  obtain ⟨t,ht⟩ := copy_last word parity pass mode before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 7,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem drop_last_of_ne_nil {α : Type} (xs : List α) (k : Nat) (hne : xs.drop k ≠ []) :
    (xs.drop k).getLast? = xs.getLast? := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => simp at hne
      | cons a xs =>
          change xs.drop k ≠ [] at hne
          change (xs.drop k).getLast? = (a :: xs).getLast?
          have he := ih xs hne
          cases xs with
          | nil => simp at hne
          | cons b xs => simpa only [List.getLast?_cons_cons] using he

theorem shift_shift (frame : NativeFrame) (a b : Position 3) :
    (frame.shift a).shift b = frame.shift (a+b) :=
  congrArg (fun origin => (⟨origin,frame.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place frame a b)

/-- Consecutive DELAY generations use the literal upward frame shift. -/
theorem delay_next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (pos 0 17 0) := by
  change run.entryFrame.shift (pos 0 (17 * ((run.generation+1 : Nat) : Int)) 0) =
    (run.entryFrame.shift (pos 0 (17 * (run.generation : Int)) 0)).shift (pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext i
  fin_cases i <;> simp [pos] <;> ring

theorem delay_continuing_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Delay.Control.DKey) (L : Nat) :
    ∃ t, (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece mode parity key
        0 0 L).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece mode parity
      key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch mode parity key) (-1)
          0).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,List.map_map,
        Function.comp_def]
    decide +kernel
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,
      List.map_append,List.getLast?_append,
    hhead,Option.some_or,zero_sub]

theorem entry_of_delay_gate (before after : Occurrence) (run : DelayRun)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (hbefore : before.frame = run.frame) (hafter : after.frame = run.next.frame)
    (hgate : before.localMove.1 = pos (-1) 18 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0)
  · rw [hbefore,hafter,delay_next_frame]
  · rw [hgate]
    funext i
    fin_cases i <;> norm_num [pos]

/-- An idle DELAY reset enters the next generation at column zero. -/
theorem delay_idle_handoff_entry (before after : Occurrence) {run : DelayRun} {phase : Nat}
    {key : run.key = .idle phase}
    (hsource : before.source = .delayIdle run phase key)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity (.idle phase) run.word.bits.length
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map,ht,Option.map_some]
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

/-- A continuing DELAY deposit tail also enters the next generation at column zero. -/
theorem delay_tail_handoff_entry (before after : Occurrence) {run : DelayRun}
    {deposit : ∃ phase bit first final, run.key = .deposit phase bit first final}
    {continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true}
    (hsource : before.source = .delayTail run deposit continuing)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  let xs := Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
      run.parity run.key
    0 0 run.word.bits.length
  let cut := (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
      (32*(run.word.bits.length : Int)-1) 0 run.key).length
  have hne : xs.drop cut ≠ [] := by
    intro hnil
    have hlen := before.index.isLt
    have hz : before.source.moves before.frame.turn = [] := by
      rw [hsource]
      change (xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2)) = []
      rw [hnil]
      rfl
    have hzlen := congrArg List.length hz
    simp only [List.length_nil] at hzlen
    omega
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity run.key run.word.bits.length
  have hdrop : (xs.drop cut).getLast? = some (pos (-1) 18 0,t) :=
    (drop_last_of_ne_nil xs cut hne).trans ht
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    change ((xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2))).getLast? = _
    rw [List.getLast?_map,hdrop]
    rfl
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

end

end Tile.Construction.Intake.HandoffEntryGeometry



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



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

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- The original station begins with its literal reader LU. -/
theorem station_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).head?=
      some (pos (-1) 1 1,Tile.Construction.Travel.TrvReader.readerTile p s b .lu) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,
    Tile.Construction.Travel.TrvReader.readerPiece, List.map_cons, List.cons_append,
        List.head?_cons,
    Tile.Construction.Travel.TrvReader.readerPos]

end Travel

/-- The exact first full tile of a placed source station. -/
theorem travelStation_head (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p
          (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Travel.station_head p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt)]
  rfl

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Passes.Delay.HandoffEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

theorem delta_phase (s : DState) (b : Bool) :
    statePhase (delta s b).2 = statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v <;> rfl

theorem run_phase (s : DState) : ∀ w,
    statePhase (Tile.Construction.Passes.Delay.Word.run s w).2 = statePhase s
  | [] => rfl
  | b::w => (run_phase (delta s b).2 w).trans (delta_phase s b)

theorem start_phase (ph : Nat) (first : Bool) :
    statePhase (startOf ph first) = ph%32 := by
  unfold startOf
  dsimp only
  split <;> rfl

theorem passStart_phase (g : Nat) :
    statePhase (Tile.Construction.Passes.Delay.Word.passStart g) = g%32 := by
  by_cases hg : g=0
  · subst g
    exact start_phase 0 true
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,hg,if_false]
    rw [start_phase,Nat.mod_mod]

/-- Final deposits pass the original suppression guard, so their held bit
is true and their first-output flag is false. No header-word premise. -/
theorem key_final_fields (s : DState) (ph : Nat) (bit first : Bool)
    (hk : keyOf s=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=statePhase s ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase ph=true := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle q => cases hk
  | output q f held seen =>
    cases f <;> cases held <;> cases seen <;>
      simp_all [keyOf,statePhase,Tile.Construction.Passes.Delay.Word.isOutPhase,q.isLt]
    obtain ⟨rfl,_,_⟩ := hk
    refine ⟨q.isLt,?_⟩
    simpa only [valid,Bool.not_false,Bool.true_or,Bool.and_true] using hv

/-- Exact control data of every final original DELAY key, including
arbitrary malformed words and generations. -/
theorem final_key_data (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=run.generation%32 ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase (run.generation%32)=true := by
  have hk' := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hk'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
    (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2 = _ at hk'
  have hf := key_final_fields _ ph bit first hk'
  have hp := (run_phase (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).trans
      (passStart_phase run.generation)
  have hph := hf.2.2.1.trans hp
  exact ⟨hf.1,hf.2.1,hph,hph ▸ hf.2.2.2⟩

/-- The actual source target preserves the original word and turned frame.
Its context alone does not assert which child source constructor occurs. -/
theorem final_target (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    before.frame=run.frame ∧
    after.source.context=⟨run.word.write run.original.bits,
      .travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode)⟩ ∧
    after.frame=run.turnedFrame := by
  have hb := before.frame_eq
  rw [hsource] at hb
  change before.frame=run.frame at hb
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hk,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact ⟨hb,htarget.1.symm,htarget.2.symm⟩

/-- An actual outgoing target excludes every nonfinal source key. -/
theorem target_final_key (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    ∃ ph bit first,run.key=.deposit ph bit first true := by
  rw [hsource] at htarget
  cases hk : run.key with
  | idle ph => simp [SourcePiece.handoff,hk] at htarget
  | dormant => simp [SourcePiece.handoff,hk] at htarget
  | deposit ph bit first final =>
    cases final with
    | false => simp [SourcePiece.handoff,hk] at htarget
    | true => exact ⟨ph,bit,first,rfl⟩

/-- The actual last fresh tile, with the original repaired full renderer. -/
theorem final_localMove (before : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length) :
    before.localMove=
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile (depositParams run dep)
            before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex
              (depositParams run dep))) := by
  obtain ⟨hb,hf,_,_⟩ := final_key_data run ph bit first hk
  subst bit
  subst first
  let a := depositParams run dep
  have hka : Tile.Construction.Passes.Delay.DepositRepairStock.key a=.deposit ph true false true :=
      hk
  have hgeo := (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hka).1
  have hn : 0<(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start a
    rw [hr]
    simp
  have hl : (before.source.moves before.frame.turn).getLast?=
      some (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map]
    rw [Tile.Construction.Arm.Parents.finRange_last hn]
    simp only [Option.map_some]
    change some (_,_) = some (_,_)
    rw [show (⟨(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length-1,by omega⟩ :
      Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
          a).length)=Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a from rfl]
    rw [hgeo]
  exact Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast hl

theorem run_word_length (run : DelayRun) :
    run.word.bits.length=run.original.bits.length :=
  Tile.Construction.Passes.Delay.Word.stageRow_length _ _

theorem column_point (L c : Nat) (hc : c<L) (x y z : Int) :
    Position.translate (columnOrigin L c) (pos x y z)=
      pos (32*(c:Int)+x) y z := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  funext d
  fin_cases d <;> simp [Position.translate,pos] <;> ring

/-- Cancel the same original entry frame from the two exact source sites.
The recipient is the genuine quarter-turned frame, not a parallel copy. -/
theorem frame_contact_coordinate (run : DelayRun) (ph : Nat) (c : Int)
    (hp : run.frame.place
        (pos (32*(run.original.bits.length:Int)+13)
          (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
      run.turnedFrame.place (pos (32*c-1) 1 0)) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-c)-15 := by
  rcases run with ⟨original,⟨origin,turn⟩,mode,parity,generation⟩
  change 17*(generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
      ph=
    32*((original.bits.length:Int)-c)-15
  fin_cases turn <;>
    have hx := congrFun hp 0 <;>
    have hy := congrFun hp 1 <;>
    simp [DelayRun.frame,DelayRun.turnedFrame,NativeFrame.place,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate,pos,Matrix.vecHead,Matrix.vecTail,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hx hy <;> omega

theorem final_parent_point (run : DelayRun) (ph : Nat)
    (hL : 0<run.original.bits.length) :
    Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
      (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
    pos (32*(run.original.bits.length:Int)+13)
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0 := by
  rw [run_word_length,column_point _ _ (by omega)]
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast]
  congr 1
  ring

/-- The exact station coordinate equation follows from the original
SourceSuccessor predecessor position. No height equation is assumed. -/
theorem station_contact_coordinate (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-(c.val:Int))-15 := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hb]; exact c.isLt
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph (by omega),column_point _ _ c.isLt] at hp
  exact frame_contact_coordinate run ph c.val hp

/-- A route child's producer has effective column L. Its exact coordinate
would require a negative height below the minimum original deposit offset. -/
theorem route_contact_false (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (hchild : after.source=.travelRoute w p mode key live) : False := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hn := after.nonemptyWord
  rw [hctx] at hn
  change run.original.bits≠[] at hn
  have hL := List.length_pos_iff.mpr hn
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph hL,hb,column_point _ _ (by omega)] at hp
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast] at hp
  have hnum : 32*((run.original.bits.length:Int)-1)+31=
      32*(run.original.bits.length:Int)-1 := by ring
  rw [hnum] at hp
  have he := frame_contact_coordinate run ph run.original.bits.length hp
  have hm := Nat.mod_lt (17*ph) (by decide : 0<32)
  have hg : (0:Int)≤run.generation := Nat.cast_nonneg _
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at he
  omega

/-- Actual contact bounds the output count directly; no claim about
arbitrarily late stages or post-exhaustion rows is needed. -/
theorem contact_outsBefore (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) (c : Nat)
    (hc : c<run.original.bits.length)
    (he :
        17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        ph=
      32*((run.original.bits.length:Int)-(c:Int))-15) :
    Tile.Construction.Passes.Delay.Word.outsBefore run.generation=run.original.bits.length-c-1 := by
  obtain ⟨_,_,hph,hOut⟩ := final_key_data run ph bit first hk
  have hphase : outputPhase
      (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32)=true := by
    have hbound : run.generation%32<32 := Nat.mod_lt _ (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hbound] at hOut
    exact hOut
  have hb := Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
    (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32) hphase
  have hr : (17*(run.generation%32))%32=(17*run.generation)%32 := by
    simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at hb he
  rw [hph,hr] at he
  rw [hr] at hb
  have hrem : (17*run.generation)%32≤16 := by omega
  have hnat : 17*run.generation=
      32*(run.original.bits.length-c-1)+(17*run.generation)%32 := by omega
  unfold Tile.Construction.Passes.Delay.Word.outsBefore
  omega

/-- A true original header and the actual contact force column zero.
The positive-column branch supplies the length bound for stage_keys. -/
theorem station_true_header_column_zero (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c)
    (hhead : run.original.bits.head?=some true) : c.val=0 := by
  have he := station_contact_coordinate before after run dep ph bit first hk hsource
    hsuccessor htarget hlast hfirst w p mode c hchild
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hbits : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hbits]; exact c.isLt
  by_contra hc0
  have hL : 2≤run.original.bits.length := by omega
  have hm := contact_outsBefore run ph bit first hk c.val hc he
  have hout := (final_key_data run ph bit first hk).2.2.2
  have hg := (Tile.Construction.Passes.Delay.Word.output_iff run.generation).2 hout
  have hstage := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hhead hL).1
    (Tile.Construction.Passes.Delay.Word.outsBefore run.generation) (by rw [hm]; omega)
  rw [hg] at hstage
  have hkey := hk.symm.trans ((Tile.Construction.Passes.Delay.Generation.run_key_eq run).trans
      hstage)
  have hfinal := (DKey.deposit.inj hkey).2.2.2
  have hlastout : Tile.Construction.Passes.Delay.Word.outsBefore run.generation=
      run.original.bits.length-1 := of_decide_eq_true hfinal.symm
  omega

/-- Only the two literal header rows are inspected. -/
theorem travel_header_false_sink (mode : Tile.Construction.Travel.TrvKey.Mode) :
    Tile.Construction.Travel.TrvControl.step (Tile.Construction.Travel.TrvControl.initial mode)
        false=badState := by
  cases mode <;> decide

/-- Only the two transitions of literal row 11 are inspected. -/
theorem travel_sink_absorbing (b : Bool) :
    Tile.Construction.Travel.TrvControl.step badState b=badState := by
  cases b <;> decide

theorem sink_prefix_run (mode : Tile.Construction.Travel.TrvKey.Mode) : ∀ xs : List Bool,
    (bitRun (Engine.delta (.travel mode)) badState xs).2=badState
  | [] => rfl
  | b::bs => by
    have hs := travel_sink_absorbing b
    simpa only [bitRun,Engine.delta,hs] using sink_prefix_run mode bs

/-- Every positive original prefix beginning false has actual state 11;
this is induction on the remaining input, not a controller census. -/
theorem false_header_prefix_sink (mode : Tile.Construction.Travel.TrvKey.Mode)
    (w : List Bool) (c : Nat) (hw : w.head?=some false) (hc : 0<c) :
    Engine.stateAt (.travel mode) w c=badState := by
  obtain ⟨rest,hr⟩ : ∃ rest,w.take c=false::rest := by
    cases w with
    | nil => simp at hw
    | cons b bs =>
      have hb : b=false := by simpa using hw
      subst b
      cases c with
      | zero => omega
      | succ c => exact ⟨bs.take c,rfl⟩
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,hr,bitRun,
      Engine.delta,Engine.initial]
  rw [travel_header_false_sink]
  exact sink_prefix_run mode rest

/-- These four closed mode/parity spellings use only literal state 11. -/
theorem sink_lo_ne_gate (mode : Mode) (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p badState 3)≠
      Tile.Construction.Family.F0DelayTagged.gateBase mode p := by
  cases mode <;> cases p <;> decide

/-- The complete source LO spelling after a false header cannot be the
original DELAY launch gate at any positive actual prefix. -/
theorem false_header_lo_ne_gate (mode : Tile.Construction.Travel.TrvKey.Mode) (dmode : Mode)
    (p : Parity) (w : List Bool) (c : Nat)
    (hw : w.head?=some false) (hc : 0<c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mode) w c) 3)≠
        Tile.Construction.Family.F0DelayTagged.gateBase dmode p := by
  rw [false_header_prefix_sink mode w c hw hc]
  exact sink_lo_ne_gate dmode p

theorem entry_routeDirection_translate
    (v a b : Position 3) :
    Tile.Construction.Select.Select.routeDirection
        (Position.translate v a) (Position.translate v b) =
      Tile.Construction.Select.Select.routeDirection a b := by
  unfold Tile.Construction.Select.Select.routeDirection
  have hf :
      (fun d : Direction 3 =>
        decide (nbr (Position.translate v a) d =
          Position.translate v b)) =
      (fun d : Direction 3 => decide (nbr a d = b)) := by
    funext d
    rw [Tile.Checker.FiniteSingletonTrace.route_nbr_translate]
    simp only [(Position.translate_injective v).eq_iff]
  rw [hf]

/-- The actual LU lies at local (-1,1,1), its declared producer
    at (-1,1,0). This is a six-direction lookup, not a state census. -/
theorem entry_lu_raw_inFace (v : Position 3) :
    Tile.Construction.Select.Select.routeDirection
      (Position.translate v (pos (-1) 1 1))
      (Position.translate v (pos (-1) 1 0)) = zm := by
  rw [entry_routeDirection_translate]
  decide

/-- The original first physical move is obtained from the emitted list,
    without discarding any faces of its full tile. -/
theorem occurrence_placed_head_zero
    (r : Occurrence) (hzero : r.index.val = 0) :
    (Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (r.source.moves r.frame.turn)).head? =
      some (r.position,r.tile) := by
  have hn : 0 < (r.source.moves r.frame.turn).length := by
    have hi := r.index.isLt
    omega
  have hraw :
      (r.source.moves r.frame.turn).head? =
        some r.localMove := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
    simp only [Occurrence.localMove,hzero]
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  rw [List.head?_map,hraw]
  rfl

/-- The exact source-selected TRAVEL station, at its actual first
    occurrence, exposes the complete physical LU tile and the genuine
    downward input direction. -/
theorem actual_travel_first_lu
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) ∧
      after.inputFace = zm := by
  have hh := Tile.Construction.Arm.Parents.travelStation_head
    w p mu c after.frame
  have hocc := occurrence_placed_head_zero after hfirst
  rw [hchild] at hocc
  have hpair := Option.some.inj (hocc.symm.trans hh)
  have htile :
      after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) :=
    congrArg Prod.snd hpair
  have hlocal :
      after.localMove.1 =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1) := by
    have hp := congrArg Prod.fst hpair
    change after.frame.place after.localMove.1 =
      after.frame.place
        (Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1)) at hp
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow
        after.frame.turn.val)
    exact add_left_cancel hp
  have hpred :
      after.predecessorLocal =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 0) := by
    simp only [Occurrence.predecessorLocal,dif_pos hfirst]
    rw [hchild]
    rfl
  refine ⟨htile,?_⟩
  unfold Occurrence.inputFace
  rw [hlocal,hpred,entry_lu_raw_inFace]
  change QuarterTurn.rotateDirection
    (Tile.Construction.Native.QT.rhoPow after.frame.turn.val) zm = zm
  generalize after.frame.turn = t
  fin_cases t <;> rfl

theorem actual_travel_first_lu_face
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile zm =
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) := by
  have ht := (actual_travel_first_lu after w p mu c hchild hfirst).1
  rw [ht,Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Frames.Frozen.tile_apply]
  have hz :
      ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow after.frame.turn.val)).symm zm) = zm := by
    generalize after.frame.turn = t
    fin_cases t <;> rfl
  rw [hz]
  simp [Tile.Construction.Travel.TrvReader.readerTile]

/-- the source analysis: the original full parent F1-tagged gate and the original
    first TRAVEL station .lu receiver have the same BASE LO String.
    No extra assumptions, no source replacement, no global theorem. -/
theorem final_station_lo_contact
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key = .deposit ph bit first true)
    (hsource : before.source = .delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 =
      (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0)
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase run.mode p := by
  let a := depositParams run dep

  /- 1. Checked control and target APIs: no repeated phase derivation. -/
  have hfields := final_key_data run ph bit first hk
  have hkey : Tile.Construction.Passes.Delay.DepositRepairStock.key a =
      .deposit ph true false true := by
    change run.key = .deposit ph true false true
    simpa only [hfields.1,hfields.2.1] using hk
  obtain ⟨hbefore,hcontext,hafter⟩ :=
    final_target before after run dep ph bit first hk hsource htarget
  have hparity : p = uniformLaunch run.parity ph := by
    have hctx := congrArg RunContext.kind hcontext
    rw [hchild] at hctx
    change RunKind.travel p mu =
      RunKind.travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode) at hctx
    injection hctx with hpar _
  have hturn : after.frame.turn =
      (1 : Fin 4) + before.frame.turn := by
    calc
      after.frame.turn = run.turnedFrame.turn :=
        congrArg NativeFrame.turn hafter
      _ = (1 : Fin 4) + run.frame.turn := rfl
      _ = (1 : Fin 4) + before.frame.turn :=
        congrArg (fun j : Fin 4 => (1 : Fin 4) + j)
          (congrArg NativeFrame.turn hbefore).symm

  /- 2. The CHECKED exact last source move supplies the complete F1
     newTile; its physical +z face is evaluated by the ORIGINAL serial
     output rule, including the intrinsic gate-tag ONE. -/
  have hlastMove :=
    final_localMove before run dep ph bit first hk hsource hlast
  have hparentTile : before.tile =
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
        (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a) := by
    change before.localMove.2 = _
    exact congrArg Prod.snd hlastMove
  have hprefix :
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) =
      some (zp,.gate run.mode (uniformLaunch run.parity ph)) := by
    rw [hkey]
    rfl
  have hrawGate :=
    Tile.Construction.Passes.Delay.DepositRepairContacts.newTile_last_output
      a before.frame.turn zp
      (.gate run.mode (uniformLaunch run.parity ph))
      hprefix (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hkey).2
  rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] at hrawGate
  have hparentFace :
      before.tile zp =
        some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,
            after.frame.turn)) := by
    rw [hparentTile]
    simpa only [hparity,hturn] using hrawGate

  /- 3. The actual index-0 child direction and the original *complete*
     reader tile. No abstract receiver, handwaved inputFace, or substitution
     of renderedLU for the actual station head. -/
  obtain ⟨hchildTile,hinput⟩ :=
    actual_travel_first_lu after w p mu c hchild hfirst
  have hchildFace :=
    actual_travel_first_lu_face after w p mu c hchild hfirst
  obtain ⟨g,hrecv,hsend⟩ := hsuccessor.port
  rw [hinput] at hrecv hsend
  have hsend' : before.tile zp = some g := by
    simpa only [show zm.opposite = zp by decide] using hsend
  have hframed :
      Tile.Construction.Frames.Frozen.label after.frame.turn
          (Tile.Construction.Travel.TrvSpelling.northPortSpell
            (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
        Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) := by
    apply Option.some.inj
    calc
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) =
          after.tile zm := hchildFace.symm
      _ = some g := hrecv
      _ = before.tile zp := hsend'.symm
      _ = some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn)) :=
          hparentFace

  /- 4. Both faces are rendered in exactly after.frame.turn. Only
     NOW cancel the common rendering. No F1/plainTile identification. -/
  apply Tile.Construction.Frames.Frozen.label_injective after.frame.turn
  calc
    Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
      Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) :=
          hframed
    _ = Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p) := by
      rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
        ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

theorem false_head_of_ne_true (w : List Bool) (hne : w≠[])
    (ht : w.head?≠some true) : w.head?=some false := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons b rest => cases b <;> simp_all

/-- The remaining original DELAY-new handoff arm, for every source word
and generation. The first-bit split is internal to the proof. -/
theorem delay_new_handoff_entry
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0) :
    Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry (code := code) (hcode := hcode)
        (hseed := hseed)
      (.outgoing after) := by
  obtain ⟨ph,bit,first,hk⟩ := target_final_key before after run dep hsource htarget
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  cases hchild : after.source
  case travelStation w p mode c =>
    have hz : c.val=0 := by
      by_cases hhead : run.original.bits.head?=some true
      · exact station_true_header_column_zero before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild hhead
      · by_contra hc0
        have hn := after.nonemptyWord
        rw [hctx] at hn
        change run.original.bits≠[] at hn
        have hh := false_head_of_ne_true run.original.bits hn hhead
        have hw := congrArg RunContext.word hctx
        rw [hchild] at hw
        change w=run.word.write run.original.bits at hw
        have hbits : w.bits=run.original.bits := by rw [hw]; rfl
        have hhead' : w.bits.head?=some false := by rw [hbits]; exact hh
        have hne := false_header_lo_ne_gate mode run.mode p w.bits c.val hhead' (by omega)
        exact hne (final_station_lo_contact before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild)
    simpa only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,hchild] using And.intro hz
        hfirst
  case travelRoute w p mode key live =>
    exact (route_contact_false before after run dep ph bit first hk hsource hsuccessor
      htarget hlast hfirst w p mode key live hchild).elim
  all_goals
    have hkind := congrArg RunContext.kind hctx
    simp only [hchild,SourcePiece.context] at hkind
    cases hkind

/-- Every outgoing source handoff enters its actual run context. This
consumes all previously checked arms and the final-DELAY proof above. -/
theorem handoffEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length=1) : Tile.Construction.Passes.Cbp.MaterialStep.HandoffEntry code hcode
        hseed := by
  intro before after hsuccessor htarget hlast hfirst
  cases hsource : before.source
  case bterm w side odd ex =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.bterm_handoff_entry before after hsource
        htarget hfirst
  case lift1 w p key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.lift_handoff_entry before after hsource
        htarget hfirst
  case copy w p pass mode =>
    by_cases hp : pass.val=0
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_zero_handoff_entry before after
        hsource hp htarget hfirst
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_one_handoff_entry before after
        hsource hp
        hsuccessor htarget hlast hfirst
  case travelRoute w p mode key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.travel_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case delayIdle run ph key =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_idle_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case delayNew run dep =>
    exact delay_new_handoff_entry before after run dep hsource hsuccessor htarget hlast hfirst
  case delayTail run dep hc =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_tail_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case tdmRoute w pass mode p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdm_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case tdnRoute w pass p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdn_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  all_goals simp [hsource,SourcePiece.handoff] at htarget

end

end Tile.Construction.Passes.Delay.HandoffEntry



end

-- source: Tile.Construction.Passes.Out.OutgoingSamePath
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingSamePath

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Iter

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

end Iter

section Main

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

/-- Under `At`, an OUT context is the OUT pass of the root on the word `wOut`. -/
theorem at_out_kind {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) {side : Fin 4} {odd : Bool} (hk : ctx.kind = .out side odd) :
    segAt bay idx = .out ∧ side = ρ.side ∧ odd = !ρ.fanParity ∧ ctx.word.bits = wOut ρ bay := by
  have hcl := hA.2.2.2.2
  cases hs : segAt bay idx with
  | out =>
    rw [hs] at hcl
    rw [hcl.2.2.1] at hk
    simp only [RunKind.out.injEq] at hk
    exact ⟨rfl, hk.1.symm, hk.2.symm, hcl.2.2.2⟩
  | lift =>
    rw [hs] at hcl
    rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j => rw [hs] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | dly j =>
    rw [hs] at hcl; obtain ⟨run, hctx, -⟩ := hcl; rw [hctx] at hk; cases hk
  | tdm j => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

end Main

section Registered

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

end Registered

end Tile.Construction.Passes.Out.OutgoingSamePath



end

end

-- source: Tile.Construction.Head.EvenCbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenCbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList driver carried_union_parent)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The original route obligations specialize to singleton entries at an
actual deterministic dispatch row. No new finite certificate is used. -/
theorem numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows)
    (ho : (tab side).base.data.opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (tab side).base.data.keyOf r.t ∈ (tab side).base.data.liveKeys) :
    RouteOKC (srcSys (tab side)) (selIndex (srcSys (tab side)))
      (occList r.b final).toFinset
      ((route (tab side).base.data r final).map fun m => (m,none)) := by
  have hs : r.s < (tab side).base.data.n := (((tab side).base.data.mem_rows r).mp hr).1
  have hp : (tab side).base.data.pick r.s r.b false = (r.bp,r.t) :=
      Tile.Construction.Passes.Out.PrefixEffect.pick_of_single ho
  have row : (tab side).base.data.rowOf r.s r.b false = r := by
    cases r
    simp only [Data.rowOf,hp]
  have alt : (tab side).base.data.altOf r.s r.b false = none := by
    simp [Data.altOf,ho]
  have h := (srcSys_obligations (tab side)).route ⟨r.s,hs⟩ (r.b,false) final (by
    intro hf
    simpa only [driver,hp,decide_eq_true_eq] using live hf)
  simp only [driver,hp,row,alt,carried_union_parent] at h
  have entry : (tab side).base.data.slotEntry r none =
      (fun x : Slot => ((x.1,(tab side).base.data.tile x.2.1 r),none)) := by
    funext x
    dsimp only [Data.slotEntry]
    simp only [ite_self]
  rw [entry] at h
  simpa only [route,station,List.map_append,List.map_singleton,List.map_map,
    Function.comp_def] using h

/-- Extract a local step at an arbitrary ordinal, retaining exactly the
initial cut and the earlier entries. -/
theorem route_at {S : System 3 Label} {ix : PortIndex 3 Label}
    (l : List (PhysicalMove 3 Label)) (occ : Finset (Position 3))
    (h : RouteOKC S ix occ (l.map fun m => (m,none)))
    (j : Nat) (hj : j+1 < l.length) :
    ∃ out, LocalStepC S ix
      (occ ∪ ((l.take j).map Prod.fst).toFinset)
      (l[j]'(by omega)) out ((l[j+1]'hj),none) := by
  induction l generalizing occ j with
  | nil => simp at hj
  | cons x xs ih =>
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      obtain ⟨step,rest⟩ := h
      cases j with
      | zero => simpa using step
      | succ j =>
        have htail : j+1 < (y::ys).length := by simp only [List.length_cons] at hj ⊢; omega
        obtain ⟨out,ho⟩ := ih (insert x.1 occ) rest j htail
        refine ⟨out,?_⟩
        have cut : insert x.1 occ ∪ (((y::ys).take j).map Prod.fst).toFinset =
            occ ∪ (((x::y::ys).take (j+1)).map Prod.fst).toFinset := by
          ext p
          simp [List.take_succ_cons,or_assoc,or_left_comm,or_comm]
        simpa only [List.getElem_cons_succ,cut] using ho

theorem frame_nbr (f : NativeFrame) (offset p : Position 3) (e : Direction 3) :
    nbr (f.place (Position.translate offset p)) (f.direction e) =
      f.place (Position.translate offset (nbr p e)) := by
  change nbr (f.place (Position.translate offset p))
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext a
  simp [nbr,Position.translate_apply,add_comm,add_left_comm,add_assoc]

theorem frame_direction (side : Fin 4) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (e : Direction 3) :
    f.direction e = σk side e := by rw [NativeFrame.direction,hf]; rfl

/-- Pull an actual whole-stock contact back into the exact numeric source
fibre. The initial LU input is returned explicitly for vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side false ((tab side).base.data.tile x.2.1 r)) other e) :
    ∃ d : Direction 3, e = σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (srcSys (tab side)) ((tab side).base.data.tile x.2.1 r) d ∧
        other = renderSelect side false v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he,render_face] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  obtain ⟨a,ha⟩ := Tile.Construction.Orientation.SelectOccurrence.rowOf_exists _ (tab side).base.wf
      r hr
  have hbp : ((tab side).base.data.pick r.s r.b a).1 = r.bp := congrArg Row.bp ha
  have fibre := Tile.Construction.Orientation.SelectFibre.slot_star_fibre side
    ⟨r.s,(((tab side).base.data.mem_rows r).mp hr).1⟩ r.b a j x
    (by simpa only [hbp] using hx) d l (by simpa only [ha] using hl) entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (σk side d).opposite
      (some (Tile.Construction.Select.Fibres.rlab side l)) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel,Tile.Construction.Select.Fibres.rlab] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  exact ⟨v,by simpa only [ha] using hv,hvEq.symm⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Head.EvenCbpRegistration



end

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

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

theorem faceFor_involutive (l : Label) (e : Direction 3) :
    faceFor l (faceFor l e) = e := by
  unfold faceFor
  split_ifs
  · exact swapFace_involutive e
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

theorem cellMap_injective (read : Bool) (p q : Position 3)
    (hp : p ≠ anchor read + pos 0 0 1) (hq : q ≠ anchor read + pos 0 0 1)
    (he : cellMap read p = cellMap read q) : p = q := by
  by_cases pm : p = anchor read + pos (-1) 0 0
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · exact pm.trans qm.symm
    · have h : anchor read + pos 0 0 1 = q := by
        simpa only [cellMap,if_pos pm,if_neg qm] using he
      exact (hq h.symm).elim
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · have h : p = anchor read + pos 0 0 1 := by
        simpa only [cellMap,if_neg pm,if_pos qm] using he
      exact (hp h).elim
    · simpa only [cellMap,if_neg pm,if_neg qm] using he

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
    all_goals norm_num [anchor,pos,Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at slab

/-- No original source tile occupies the replacement cell. -/
theorem replacement_absent (side : Fin 4) (read write : Bool) :
    anchor read + pos 0 0 1 ∉ ((Tile.Construction.Family.Select.oddData side).slots read write).map
        Prod.fst := by
  intro hp
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,hp⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    rw [hp] at slab
    cases read <;> norm_num [anchor,pos,Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at slab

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

theorem odd_data (side : Fin 4) : cbpData side true =
    (Tile.Construction.Family.Select.oddData side).elbow := by
  simp only [cbpData,if_true]

theorem tile_lu (side : Fin 4) (r : Row) :
    (Tile.Construction.Family.Select.oddData side).elbow.tile
        (Tile.Construction.Family.Select.oddData side).elbow.luKind r =
      (Tile.Construction.Family.Select.oddData side).elbow.luTile r.s := by
  exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).tile_lu r

end Elbow

/-- Actual whole-star contact is pulled back to the installed odd numeric
system; the initial input remains explicit for actual vacancy exclusion. -/
theorem contact_numeric (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (other : PhysicalTile 3 String) (e : Direction 3)
    (stock : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderSelect side true ((Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r))
          other e) :
    ∃ d : Direction 3, e = Tile.Construction.Labels.SelExhaustion.σk side d ∧
      ((j = 0 ∧ d = zm) ∨ ∃ v,
        v ∈ incomingTiles (Elbow.numeric_system side) ((Tile.Construction.Family.Select.oddData
            side).elbow.tile x.2.1 r) d ∧
        other = renderSelect side true v) := by
  let perm := Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      side).val)
  let d := perm.symm e
  have he : Tile.Construction.Labels.SelExhaustion.σk side d = e := Equiv.apply_symm_apply perm e
  refine ⟨d,he.symm,?_⟩
  by_cases entry : j = 0 ∧ d = zm
  · exact Or.inl entry
  right
  obtain ⟨label,hface,hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  rw [← he] at hface
  unfold renderSelect at hface
  rw [Tile.Construction.Frames.Frozen.tile_apply,Tile.Construction.Labels.SelExhaustion.σk_symm]
      at hface
  simp only [GlueLift.liftTile_apply,Option.map_map,Function.comp_def] at hface
  obtain ⟨l,hl,hlabel⟩ := Option.map_eq_some_iff.mp hface
  have fibre := Tile.Construction.Odd.SlotReceiver.slot_star_fibre side r hr j x hx d l hl entry
  have mem : other ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      (Tile.Construction.Labels.SelExhaustion.σk side d).opposite
      (some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (Tile.Construction.Family.SelectSpelling.spell side (true,l)))) := by
    apply Tile.Construction.Family.Inventory.mem_fibre.mpr
    refine ⟨stock,?_⟩
    simpa only [he,← hlabel] using hother
  rw [fibre] at mem
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp mem
  obtain ⟨hv,hrecv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,?_,hvEq.symm⟩
  apply mem_incomingTiles.mpr
  refine ⟨hv,?_⟩
  change 0 < physics.bond (v d.opposite) (((Tile.Construction.Family.Select.oddData side).elbow.tile
      x.2.1 r) d)
  rw [hrecv,hl]
  simp [GluePhysics.bond,physics]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

open Tile.Construction.Head.EvenCbpRegistration (station route)

end

end Tile.Construction.Odd.CbpRegistration



end

-- source: Tile.Construction.Passes.Out.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Descending an actual registered OUT station to its index-zero registration keeps the
column and the inherited output prefix. -/
theorem out_station_zero {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c),
        r.source = .outStation word side odd c trace →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (r0 : Occurrence) (c0 : Fin word.bits.length) (trace0 : OutColumn side odd word.bits c0),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing r0 ∧
          r0.source = .outStation word side odd c0 trace0 ∧ r0.index.val = 0 ∧
          r0.frame = r.frame ∧ c0.val = c.val ∧ trace0.writtenPrefix = trace.writtenPrefix := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered c trace piece
    by_cases zero : r.index.val = 0
    · exact ⟨p, le_rfl, r, c, trace, registered, piece, zero, rfl, rfl, rfl⟩
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (zero (outgoingJoin_first successor.graph)).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨hf, hi, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent c trace (hs.trans piece)
          exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf, cv, wp⟩
        · unfold PendingRefinement at refine
          split at refine
          · rename_i w' d' p' c' before w'' d'' p'' c'' after hb ha'
            rw [piece] at ha'
            cases ha'
            obtain ⟨rfl, rfl, rfl, hcol, -, hwp, -⟩ := refine
            obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
              ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
                previous hparent c' before hb
            exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf,
              cv.trans hcol, wp.trans hwp⟩
          · exact refine.elim
        · exact (zero first).elim
        · exact (zero first).elim

/-- An index-zero registration of a nonzero OUT column was joined from the completed previous
column, with the source's written relation. -/
theorem out_station_prev {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c)
    (piece : r.source = .outStation word side odd c trace) (zero : r.index.val = 0)
    (positive : 0 < c.val) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence) (c1 : Fin word.bits.length) (trace1 : OutColumn side odd word.bits c1),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      b.source = .outStation word side odd c1 trace1 ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length ∧ b.frame = r.frame ∧
      c.val = c1.val + 1 ∧ trace.writtenPrefix = trace1.writtenPrefix ++ [trace1.row.bp] := by
  obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
  cases href : (raw.parent p).atom.ref with
  | seed a =>
    have initial := hseedC a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
    rw [registered] at edge
    generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
    cases edge with
    | dispatchOutgoing previous _ successor =>
      have join := successor.graph
      unfold Dispatch.OutgoingJoin at join
      split at join
      · rename_i root live bay word' side' odd' column trace' hps hcs
        rw [piece] at hcs
        cases hcs
        omega
      · exact join.elim
    | outgoing previous _ successor =>
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · rw [piece] at join
        generalize hbs : previous.source = bs at join
        cases join with
        | outNext _ _ _ c1 _ before _ column _ written =>
          exact ⟨parent, earlier, previous, c1, before, hparent, hbs, last, frame, column, written⟩
      · have entry := Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor
          target last first
        simp only [IsEntry, piece] at entry
        omega

end Tile.Construction.Passes.Out.StripWriters



end

-- source: Tile.Construction.Passes.Out.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.EntryAncestry (Reg)

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

open Tile.Construction.Select.ReturnRegistration (not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem reg_cell (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (r : Occurrence) (registered : Reg T (.outgoing r : AuthSource code hcode hseed))
    (position : r.position = (history.placement c).position) : False := by
  obtain ⟨a,ha,hs⟩ := registered
  have hnode := (T.1 a ha).node_eq
  rw [hs] at hnode
  have hp : (history.placement a).position = r.position := (congrArg Prod.fst hnode).symm
  exact not_earlier_cell c a (by omega) (hp.trans position)

theorem prior_mem_Blk (before : Occurrence) (q : Position 3)
    (member : q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
      fun m => before.frame.place m.1) :
    q ∈ (AuthSource.outgoing before : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ member)

end

end Tile.Construction.Passes.Out.ReturnRegistration



end

-- source: Tile.Construction.Head.EvenOutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenOutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (geomB readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Labels.SelExhaustion (tab srcSys srcSys_obligations σk render_face)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station route numeric_route route_at frame_nbr frame_direction contact_numeric)

open Tile.Construction.Passes.Out.ReturnRegistration (prior_mem_Blk reg_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory Tile.Construction.Passes.Delay.DepositRepairStock.E Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator Tile.Construction.Platform.Construction.codeData

/-- The original reference geometry rules out a station cell at the reset
head position. This uses the existing generic slab property. -/
theorem slot_geometry (side : Fin 4) (b bp : Bool) (x : Slot)
    (hx : x ∈ (tab side).base.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧
      (x.1 0 = 31 → x.1 = pos 31 1 0 ∨ 6 ≤ x.1 2) := by
  have h := List.all_eq_true.mp ((tab side).base.wf.geometry b bp) x hx
  simp only [geomB,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not] at h
  tauto

/-- An actual positive numeric receiver at the reset cell is the literal
last-fork head; arbitrary numeric states and all source ordinals remain. -/
theorem reset_receiver (side : Fin 4) (r : Row)
    (hr : r ∈ (tab side).base.data.rows) (j : Nat) (x : Slot)
    (hx : ((tab side).base.data.slots r.b r.bp)[j]? = some x)
    (e : Direction 3) (label : Label)
    (face : (tab side).base.data.tile x.2.1 r e = some label)
    (v : PTile) (incoming : v ∈ incomingTiles (srcSys (tab side))
      ((tab side).base.data.tile x.2.1 r) e)
    (atReset : nbr x.1 e = pos 31 2 0) :
    j+1 = ((tab side).base.data.slots r.b r.bp).length ∧ e = yp ∧
      ∃ key : Tile.Construction.Family.SelectKeyedRoute.Key,
        (tab side).base.data.keyOf r.t = Tile.Construction.Orientation.SelectExtras.keyCode key ∧
        v = Tile.Construction.Orientation.SelectExtras.sourceHead key := by
  have gx := slot_geometry side r.b r.bp x (List.mem_of_getElem? hx)
  have coords := congrArg (fun q : Position 3 => (q 0,q 1,q 2)) atReset
  have dirs : e = xp ∨ e = yp := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exact Or.inl rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exact Or.inr rfl
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
    · exfalso
      simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
        AxisSign.coefficient,Pi.single_apply] at coords
      have endCase := gx.2.2 (by omega)
      rcases endCase with h | h
      · have := congrArg (fun q : Position 3 => q 1) h
        simp only [pos,Matrix.cons_val_one,Matrix.cons_val_zero] at this
        omega
      · omega
  obtain ⟨vstock,vface⟩ := Tile.Construction.Orientation.SelectContact.source_incoming_faces
    side _ v e label face incoming
  rcases dirs with rfl | rfl
  · exfalso
    change (x.2.1.face xp).map _ = some label at face
    obtain ⟨⟨c,A⟩,rawFace,spell⟩ := Option.map_eq_some_iff.mp face
    have clsEq : label.1 = c := congrArg Prod.fst spell.symm
    have src : ((Tile.Construction.Family.Select.evenData side).slots r.b r.bp)[j]? = some x := by
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
      exact hx
    have nonboundary : Tile.Construction.Select.ShapeFacts.boundary r.b j xp = false := by
      simp [Tile.Construction.Select.ShapeFacts.boundary,xp,ym,yp,zm,zp]
    rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage _ v).mp vstock with
      ⟨z,rfl⟩ | extra
    · have zclass := Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
        _ z.slot.2.1 z.row xp.opposite label vface
      rw [clsEq] at zclass
      have zslot : ((Tile.Construction.Family.Select.evenData side).slots z.row.b z.row.bp)[z.index]? =
          some z.slot := by
        rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
        exact z.slot_at
      have posEq := (Tile.Construction.Select.ShapeIdx.recv side src rawFace nonboundary zslot zclass).1
      have gz := slot_geometry side z.row.b z.row.bp z.slot z.slot_mem
      rw [posEq,atReset] at gz
      simp [pos] at gz
    · have extra' : v ∈ (Tile.Construction.Family.Select.evenData side).extras := by
        rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side]
        exact extra
      have no := Tile.Construction.Select.ShapeIdx.recv_extra side src rawFace nonboundary v extra'
      apply no
      rw [vface]
      simp only [Option.map_some,clsEq]
  · have xp : x.1 = pos 31 1 0 := by
      funext axis
      have c := congrFun atReset axis
      fin_cases axis <;> simp [nbr,Position.translate,Direction.step,pos,yp,
        AxisSign.coefficient,Pi.single_apply] at c ⊢ <;> omega
    let xs := (tab side).base.data.slots r.b r.bp
    have bound : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    have lastpos := (tab side).base.wf.last r.b r.bp
    change (xs.getLast?).map Prod.fst = some (pos 31 1 0) at lastpos
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at lastpos
    have nodup : (xs.map Prod.fst).Nodup := by
      exact (List.nodup_append.mp ((tab side).base.wf.nodup r.b r.bp false)).1
    have current : (xs[j]'bound).1 = pos 31 1 0 := by
      have eq := Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hx)
      exact (congrArg (fun z : Slot => z.1) eq).trans xp
    have index : j = xs.length-1 := by
      apply (List.Nodup.getElem_inj_iff nodup
        (hi := by simpa using bound) (hj := by simp only [List.length_map]; omega)).mp
      simpa only [List.getElem_map] using current.trans (Option.some.inj lastpos).symm
    have last : j+1 = xs.length := by omega
    let o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence side := ⟨r,hr,j,x,hx⟩
    have len : xs.length = Tile.Construction.Select.BondGraph.shapeLen r.b := by
      have h := Tile.Construction.Select.BondGraph.shape_length side r.b r.bp
      change ((Tile.Construction.Family.Select.evenData side).slots r.b r.bp).length = _ at h
      rw [← Tile.Construction.Orientation.CertSelNativeProved.tab_data side] at h
      exact h
    have exactFace := Tile.Construction.Orientation.SelectSourceContact.last_yp o (by
      change j = Tile.Construction.Select.BondGraph.shapeLen r.b-1
      omega)
    have val : label = (37,[(tab side).base.data.keyOf r.t]) :=
      Option.some.inj (face.symm.trans exactFace)
    have vf : v ym = some (37,[(tab side).base.data.keyOf r.t]) := by
      simpa only [show yp.opposite = ym from rfl,val] using vface
    rcases (Tile.Construction.Orientation.SelectOccurrence.stock_coverage _ v).mp vstock with
      ⟨z,rfl⟩ | extra
    · have bad := Tile.Construction.Select.ShapeIdx.no_ym37 side
        (Tile.Construction.Orientation.SelectSourceContact.even_slot_at z)
      have eq := Tile.Construction.Orientation.SelectSourceContact.class_of_tile_face
        _ z.slot.2.1 z.row ym (37,[(tab side).base.data.keyOf r.t]) vf
      exact False.elim (bad eq)
    · obtain ⟨key,whole⟩ := Tile.Construction.Orientation.SelectExtras.source_coverage side v extra ym
        (by rw [vf]; exact Option.some_ne_none _)
      have code : (tab side).base.data.keyOf r.t = Tile.Construction.Orientation.SelectExtras.keyCode key := by
        rw [whole,Tile.Construction.Orientation.SelectExtras.source_input] at vf
        exact ((List.cons.inj (congrArg Prod.snd (Option.some.inj vf))).1).symm
      exact ⟨last,rfl,key,code,whole⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- Only the original carried word is extracted from strict-past Tower
ancestry; no productive completion of its OUT bay is asserted. -/
theorem tower_word (T : Tower raw n) (p : history.NonseedOccurrence)
    (hp : history.rank p < n) (d : Occurrence) (registered : (T.1 p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) :
    ∃ (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3),
      word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay := by
  obtain ⟨root,bay,_,_,s,_,idx,i,hAt⟩ :=
    Tile.Construction.Tower.Outputs.outgoingEnvelopeB raw n T p hp d registered
  have kind : d.source.context.kind = .out side false := by rw [piece]; rfl
  obtain ⟨_,_,_,bits⟩ := Tile.Construction.Passes.Out.OutgoingSamePath.at_out_kind hAt kind
  refine ⟨root,bay,?_⟩
  simpa only [piece,SourcePiece.context] using bits

theorem active_of_word (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay) :
    Tile.Construction.Passes.Out.PrefixEffect.ActiveRun (Tile.Construction.Passes.Out.Word.outTable side false).base.data 1 word.bits := by
  rw [bits]
  exact Tile.Construction.Passes.Out.Word.word_active side false (Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay)
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) _
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)

/-- The prefix's real active endpoint determines every option at its
current read. No option list or source state table is evaluated. -/
theorem trace_opts (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun (Tile.Construction.Passes.Out.Word.outTable side false).base.data 1 word.bits) :
    (cbpData side false).opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
  let B := Tile.Construction.Passes.Out.Word.outTable side false
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side false
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side false).path_scan
  have rd := (Tile.Construction.Passes.Out.Word.outTable_fact side false).row_det
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps rd
  have path := M.outputPath tr.path
  have scan := ps _ _ _ path
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have det (r : Row) (hr : r ∈ (cbpData side false).rows) (hs : r.s = tr.state) :
      (r.bp,r.t) = (cbpData side false).pick tr.state r.b false := by
    rw [M.pick_eq]
    exact rd _ _ _ path act.2.1 r (M.rows_eq ▸ hr) hs
  have row := det tr.row tr.row_mem tr.source_eq
  let D := cbpData side false
  have wf : D.WF := by change (cbpData side false).WF; rw [even_data]; exact (tab side).base.wf
  have bound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  rcases wf.opts_cases tr.row.s bound tr.row.b with ⟨a,ha⟩ | ⟨a,b,hab⟩
  · have mem := ((D.mem_rows tr.row).mp tr.row_mem).2
    have eq : (tr.row.bp,tr.row.t) = a := by simpa only [ha,List.mem_singleton] using mem
    rw [eq,ha]
  · have all (o : Bool × Nat) (ho : o ∈ D.opts tr.row.s tr.row.b) :
        o = (tr.row.bp,tr.row.t) := by
      let r : Row := ⟨tr.row.s,tr.row.b,o.1,o.2⟩
      have hr : r ∈ D.rows := (D.mem_rows r).mpr ⟨bound,ho⟩
      have eq := det r hr tr.source_eq
      change o = D.pick tr.state tr.row.b false at eq
      exact eq.trans row.symm
    have ab : a = b := (all a (by simp only [hab,List.mem_cons,List.mem_singleton]; tauto)).trans
      (all b (by simp only [hab,List.mem_cons,List.mem_singleton]; tauto)).symm
    have nd := wf.optsFun_prop tr.row.s tr.row.b
    rw [hab,ab] at nd
    simp at nd

/-- Final scan equation for the actual trace, without packaging a live
OutExit in order to use a theorem about completed exits. -/
theorem terminal_scan (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun (Tile.Construction.Passes.Out.Word.outTable side false).base.data 1 word.bits)
    (last : col.val+1 = word.bits.length) :
    (Tile.Construction.Passes.Out.Word.outTable side false).base.data.tableScan 1 (Tile.Construction.Passes.Out.PrefixEffect.lift word.bits) =
      (tr.row.t,tr.writtenPrefix ++ [tr.row.bp]) := by
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side false
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side false).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have opts := trace_opts word side col tr active
  have pick := Tile.Construction.Passes.Out.PrefixEffect.pick_of_single opts
  rw [tr.source_eq] at pick
  rw [M.pick_eq] at pick
  have split := Tile.Construction.Passes.Out.Word.split_last word.bits col.val last
  have bits : Tile.Construction.Passes.Out.PrefixEffect.lift word.bits = Tile.Construction.Passes.Out.PrefixEffect.lift (word.bits.take col.val) ++
      Tile.Construction.Passes.Out.PrefixEffect.lift [word.bits[col.val]'col.isLt] := by
    rw [← Tile.Construction.Passes.Out.PrefixEffect.lift_append]
    exact congrArg Tile.Construction.Passes.Out.PrefixEffect.lift split
  rw [bits,Data.tableScan_append,scan]
  simp only [Tile.Construction.Passes.Out.PrefixEffect.lift_cons,Tile.Construction.Passes.Out.PrefixEffect.lift_nil,Data.tableScan,
    ← tr.read_eq,pick]

/-- An actually receiving live reset key on a last OUT column must be
BTERM. The HALT alternative is eliminated by the contact's live-key fact. -/
theorem last_bterm_key (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (last : col.val+1 = word.bits.length)
    (low : (cbpData side false).keyOf tr.row.t < 4) :
    (cbpData side false).keyOf tr.row.t = 3 := by
  have active := active_of_word word side root bay bits
  have scan := terminal_scan word side col tr active last
  let C := Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay
  let marks := Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val root.content.n (root.content.n+1)
  have dag := Tile.Construction.Transport.BayWord.stage_fan_bdag root.live root.chosen.val root.content.n root.chosen.isLt
  have range := (Tile.Construction.Transport.BayWord.chosen_range root).2
  have checked := (Tile.Construction.Passes.Out.Word.word_table side false C
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) marks
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)).2
  have originalBits : word.bits = true :: Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.render C marks) := bits
  rw [← originalBits,scan,Tile.Construction.Passes.Out.CarriedWord.out_pass C side marks (root.chosen.val+1)
    (Nat.succ_pos _) range dag] at checked
  have live : (cbpData side false).keyOf tr.row.t ∈ (cbpData side false).liveKeys := by
    rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side false
  have keys : (Tile.Construction.Passes.Out.Word.outTable side false).base.data.liveKeys = [0,1,2,3] := by
    fin_cases side <;> rfl
  split_ifs at checked
  · simpa only [Data.keyOK,kidOut,beq_iff_eq,← M.keyOf_eq] using checked
  · simp only [Data.keyOK,kidOut,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at checked
    apply False.elim
    apply checked
    rw [keys,← M.keyOf_eq]
    simpa only [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys] using live

theorem station_view (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) :
    ((d.source.moves d.frame.turn).map fun m => (d.frame.place m.1,m.2)) =
      (station (tab side).base.data tr.row).map
        (physicalMove side d.frame (cbpStationOrigin side false word.bits.length col.val)) := by
  simp only [piece,SourcePiece.moves,even_data,station,List.map_map,physicalMove]
  rfl

theorem view_at (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) :
    (d.position,d.tile) = physicalMove side d.frame
      (cbpStationOrigin side false word.bits.length col.val)
      ((station (tab side).base.data tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,even_data,station,List.length_map] using h)) := by
  have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (tab side).base.data tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even_data,station,List.length_map] using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  exact Option.some.inj h

theorem strip_mem (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) (need : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need)
    (member : need ∈ Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame) :
    need.position ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stage : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage (AuthSource.outgoing d : AuthSource code hcode hseed) =
      some (.outgoing ⟨word,.out side false⟩ d.frame) := by
    simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,piece,SourcePiece.context]
  rw [stage]
  exact List.mem_map.mpr ⟨need,(by
    simpa only [Option.elim_some,Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs] using member),rfl⟩

theorem station_last_position (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr)
    (last : d.index.val+1 = (d.source.moves d.frame.turn).length) :
    d.localMove.1 = Position.translate
      (cbpStationOrigin side false word.bits.length col.val) (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot side false tr.row.b tr.row.bp
  have hi : d.index.val+1 = ((cbpData side false).slots tr.row.b tr.row.bp).length := by
    simpa only [piece,SourcePiece.moves,List.length_map] using last
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl d.index.val hi
  simp only [Occurrence.localMove,piece,SourcePiece.moves,List.getElem_map,hx]
  rfl

/-- A previous station fork is actually registered in the strict Tower
past. It is not presumed to lie in the current source's local prefix. -/
theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side false word.bits.length col.val) (pos (-1) 1 0))) : False := by
  by_cases first : col.val = 0
  · have mem := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
      d word side col tr piece ⟨.parent,d.frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩
      (by simp [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip])
    apply free
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using mem
  · have hpn : history.rank p < n := hc ▸ hp
    obtain ⟨a,ha,d0,col0,tr0,reg0,src0,zero,fr0,idx0,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_zero T word side false (history.rank p) p hpn rfl
        d registered col tr piece
    obtain ⟨b,hb,prev,col1,tr1,reg1,src1,last,fr1,idx1,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_prev T word side false a
        (lt_of_le_of_lt ha hpn) d0 reg0 col0 tr0 src0 zero (by omega)
    apply reg_cell T c hc prev ⟨b,lt_trans hb (lt_of_le_of_lt ha hpn),reg1⟩
    have posPrev := station_last_position prev word side col1 tr1 src1 last
    change prev.frame.place prev.localMove.1 = _
    rw [posPrev,fr1,fr0,atCell]
    congr 1
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell side false word.bits.length col1.val
      (by have := col.isLt; omega)
    simpa only [show col1.val+1=col.val by omega,Tile.Construction.Passes.Cbp.StationLinks.tpos] using step

theorem read_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side false word.bits.length col.val)
      (readGuard tr.row.b)) ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.read col.val (word.bits.get col),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get col)))⟩ : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
  rfl

theorem exit_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side false word.bits.length col.val)
      (exitGuard (decide (col.val+1=word.bits.length)))) ∈
      (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.exit col.val (decide (col.val+1=word.bits.length)),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (col.val+1=word.bits.length))))⟩ : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  rfl

/-- The nonfinal certificate's reset cell is excluded by the actual
position split, not by an invented occupancy fact at a final column. -/
theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col) (piece : d.source = .outStation word side false col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk)
    (q : Position 3) (notReset : q ≠ pos 31 2 0)
    (occupied : q ∈ (occList tr.row.b false).toFinset ∪
      (((station (tab side).base.data tr.row).take d.index.val).map Prod.fst).toFinset)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side false word.bits.length col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with cut | prior
  · simp only [occList,exitGuard,ite_false,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at cut
    rcases cut with rfl | rfl | eq
    · exact producer_occupied T c hc p hp d registered word side col tr piece free atCell
    · apply free
      rw [atCell]
      exact read_occupied d word side col tr piece
    · exact notReset eq
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp prior)
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst)
      (station_view d word side col tr piece)
    simp only [← List.map_take,List.map_map] at taken
    change _ ∈ (((d.source.moves d.frame.turn).take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    rw [taken]
    refine List.mem_map.mpr ⟨m,hm,?_⟩
    simp only [Function.comp_apply,physicalMove,Prod.fst,hq]

/-- Actual positive contact selects either an ordinary next move of the
nonfinal certificate, or the exact live reset head at the true final fork. -/
theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col) (piece : d.source = .outStation word side false col tr) :
    (∃ out : Direction 3,
      let next := (route (tab side).base.data tr.row false)[d.index.val+1]'(by
        have hi := d.index.isLt
        simp only [piece,SourcePiece.moves,List.length_map,even_data] at hi
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega)
      (history.placement c).position = (physicalMove side d.frame
        (cbpStationOrigin side false word.bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect side false next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin side false word.bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) ∨
    (col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side false).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side false word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side false ((tab side).base.data.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp) := by
  dsimp only
  let D := (tab side).base.data
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin side false word.bits.length col.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,even_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have current : (d.position,d.tile) = physicalMove side d.frame O (x.1,D.tile x.2.1 tr.row) := by
    have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
    have hx' : ((tab side).base.data.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
    simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,
      station,List.getElem?_map,hx',Option.map_some] at h
    exact Option.some.inj h
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,even_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _ at bond
  have tileCurrent : d.tile = renderSelect side false (D.tile x.2.1 tr.row) := congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [even_data] using tr.row_mem
  obtain ⟨e,he,recv⟩ := contact_numeric side tr.row hr d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [frame_direction side d.frame turn]
    exact he.symm
  have native : (history.placement c).position = d.frame.place (Position.translate O (nbr x.1 e)) := by
    have curPos : d.position = d.frame.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,curPos,← dir,frame_nbr]
  rcases recv with ⟨first,rfl⟩ | ⟨v,hv,other⟩
  · have head := (tab side).base.wf.head tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) :=
      (Option.some.inj (head.symm.trans hx)).symm
    have producer : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp d registered word side col tr piece free
      (by simpa only [producer] using native)).elim
  · by_cases reset : nbr x.1 e = pos 31 2 0
    · right
      obtain ⟨lab,parentFace,_⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
      rw [he,render_face] at parentFace
      obtain ⟨l,hl,_⟩ := Option.map_eq_some_iff.mp parentFace
      obtain ⟨last,eqdir,key,keyCodeEq,whole⟩ := reset_receiver side tr.row hr d.index.val x hx
        e l hl v hv reset
      have colLast : col.val+1=word.bits.length := by
        by_contra bad
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
          d word side col tr piece
        simpa only [native,reset,O,exitGuard,bad,decide_false,Bool.false_eq_true,ite_false] using block
      obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
      have low : (cbpData side false).keyOf tr.row.t < 4 := by
        rw [even_data,keyCodeEq]
        cases key <;> decide
      have live := last_bterm_key word side root bay bits col tr colLast low
      have k : key = Tile.Construction.Family.SelectKeyedRoute.Key.bterm := by
        rw [even_data,keyCodeEq] at live
        cases key <;> simp_all [Tile.Construction.Orientation.SelectExtras.keyCode]
      have headEq : v = D.head 3 := by
        rw [whole,k]
        fin_cases side <;> rfl
      refine ⟨colLast,?_,live,?_,?_,?_⟩
      · simpa only [piece,SourcePiece.moves,List.length_map,even_data] using last
      · simpa only [reset] using native
      · rw [other,headEq]
      · simpa only [eqdir] using dir.symm
    · left
      obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
      have opts : D.opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
        simpa only [even_data] using trace_opts word side col tr (active_of_word word side root bay bits)
      have cert := numeric_route side tr.row hr opts false (by simp)
      have hi : d.index.val+1 < (route D tr.row false).length := by
        change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega
      obtain ⟨out,step⟩ := route_at (route D tr.row false) _ cert d.index.val hi
      have cur : (route D tr.row false)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
        have opt : (route D tr.row false)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
          unfold route
          rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
          simp only [station,List.getElem?_map]
          have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
          rw [hx']
          rfl
        rw [List.getElem?_eq_getElem (by omega)] at opt
        exact Option.some.inj opt
      rw [cur] at step
      have incoming : v ∈ indexedIncoming (srcSys (tab side)) (selIndex (srcSys (tab side)))
          (D.tile x.2.1 tr.row) e := by
        rw [exactAt_selIndex (srcSys (tab side)) rfl _ e]
        exact hv
      have forced : e = out := by
        by_contra neq
        rcases step.other e neq with occupied | empty
        · apply occupied_excluded T c hc p hp d registered word side col tr piece free
            (nbr x.1 e) reset _ native
          change _ ∈ (occList tr.row.b false).toFinset ∪
            (((station D tr.row ++ [D.exitMove false (pos 31 1 0) tr.row]).take d.index.val).map Prod.fst).toFinset at occupied
          rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using Nat.le_of_lt bound)] at occupied
          exact occupied
        · rw [empty] at incoming
          exact Finset.notMem_empty _ incoming
      subst e
      have target : v = ((route D tr.row false)[d.index.val+1]'hi).2 := by
        rw [step.receivers,Entry.tiles] at incoming
        exact Finset.mem_singleton.mp incoming
      refine ⟨out,?_,?_,?_,dir.symm⟩
      · simpa only [physicalMove,Prod.fst,step.position] using native
      · rw [other,target]
      · rw [hlocal]
        have h := congrArg (Position.translate O) step.position
        simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

theorem successor_of_node (before after : Occurrence)
    (graph : Tile.Construction.Passes.Out.OutgoingSource.SourceGraph before after)
    (parent : after.parent = before.ref) (frame : after.frame = before.frame)
    (pred : after.predecessorLocal = before.localMove.1)
    (out : Direction 3) (adj : nbr before.localMove.1 out = after.localMove.1)
    (bond : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.tile after.tile
      (before.frame.direction out)) : SourceSuccessor before after := by
  have reverse : nbr after.localMove.1 out.opposite = before.localMove.1 := by
    rw [← adj]
    exact nbr_nbr_opposite _ _
  have input : after.inputFace = before.frame.direction out.opposite := by
    unfold Occurrence.inputFace
    rw [frame,pred,Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
  have opp : before.frame.direction out.opposite = (before.frame.direction out).opposite :=
    QuarterTurn.rotateDirection_opposite _ out
  obtain ⟨l,hp,hc⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ bond
  refine ⟨graph,parent,?_,?_,l,?_,?_⟩
  · simp only [Occurrence.position,Occurrence.predecessorPosition,frame,pred]
  · rw [input,Occurrence.position,frame]
    change nbr (before.frame.place after.localMove.1)
      (Tile.Construction.Family.OwnedFrame.turnJ before.frame.turn out.opposite) = before.frame.place before.localMove.1
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,reverse]
  · rw [input,opp]
    exact hc
  · rw [input,opp,Direction.opposite_opposite]
    exact hp

theorem take_choice_mono (xs : List Slot) (i j : Nat) (hij : i ≤ j)
    (h : (xs.take i).any Tile.Construction.Tower.ChoiceCut.isChoice = true) :
    (xs.take j).any Tile.Construction.Tower.ChoiceCut.isChoice = true := by
  apply Tile.Construction.Tower.ChoiceCut.any_of_take (xs.take j) i
  simpa only [List.take_take,Nat.min_eq_left hij] using h

theorem serial_child (d : Occurrence) (ref : EntryRef)
    (next : d.index.val+1 < (d.source.moves d.frame.turn).length)
    (mono : d.source.choiceReached d.index.val = true → d.source.choiceReached (d.index.val+1) = true) :
    ∃ a : Occurrence, a.ref = ref ∧ a.parent = d.ref ∧ a.source = d.source ∧
      a.frame = d.frame ∧ a.index.val = d.index.val+1 ∧ Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep d a := by
  let ch : Option EntryRef := match d.choice with
    | some old => some old
    | none => if d.source.choiceReached (d.index.val+1) then some ref else none
  have eq : ch.isSome = d.source.choiceReached (d.index.val+1) := by
    cases hc : d.choice with
    | none => simp only [ch,hc]; cases d.source.choiceReached (d.index.val+1) <;> rfl
    | some old =>
      have reached : d.source.choiceReached d.index.val = true := by
        simpa only [hc,Option.isSome_some] using d.choice_eq.symm
      simpa only [ch,hc,Option.isSome_some] using (mono reached).symm
  let a : Occurrence := {d with ref:=ref,parent:=d.ref,index:=⟨d.index.val+1,next⟩,choice:=ch,choice_eq:=eq}
  refine ⟨a,rfl,rfl,rfl,rfl,rfl,?_⟩
  unfold Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep
  cases hc : d.choice with
  | some old => simp only [hc,a,ch]
  | none =>
    simp only [hc,a,ch]
    cases d.source.choiceReached (d.index.val+1) <;> simp

theorem serial_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side false word.bits col)
    (piece : d.source = .outStation word side false col tr)
    (same : a.source = d.source) (frame : a.frame = d.frame) (next : a.index.val = d.index.val+1)
    (step : Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep d a)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p)
    (node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile)) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,oldbind,oldpast⟩ := before
  refine ⟨href,?_,?_⟩
  · cases old : d.choice with
    | some ref =>
      have keep : a.choice = some ref := by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      simp only [Occurrence.ChoiceBinding,piece,old] at oldbind
      simp only [Occurrence.ChoiceBinding,same,piece,keep]
      obtain ⟨i,hi,hm,hbind⟩ := oldbind
      refine ⟨i,by omega,hm,?_⟩
      simpa only [frame] using hbind
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · simp only [Occurrence.ChoiceBinding,none,same,piece]
      · have hit := a.choice_eq
        simp only [fresh,Option.isSome_some,same,piece] at hit
        have miss := d.choice_eq
        simp only [old,Option.isSome_none,piece] at miss
        let xs := (cbpData side false).slots tr.row.b tr.row.bp
        have bound : d.index.val+1 < xs.length := by
          have h := a.index.isLt
          simpa only [same,piece,SourcePiece.moves,List.length_map,next] using h
        have mode : (xs[d.index.val+1]'bound).2.2 = Mode.choice := by
          change true = (xs.take (a.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice at hit
          change false = (xs.take (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice at miss
          rw [next,List.take_succ_eq_append_getElem bound,List.any_append,
            List.any_cons,List.any_nil,Bool.or_false,← miss,Bool.false_or] at hit
          exact of_decide_eq_true hit.symm
        simp only [Occurrence.ChoiceBinding,fresh,same,piece]
        refine ⟨⟨d.index.val+1,bound⟩,Nat.le_of_eq next.symm,mode,?_⟩
        rw [href]
        change history.lookup (history.rank c) = some _
        rw [history.lookup_rank]
        apply congrArg some
        apply node.symm.trans
        simp only [Occurrence.position,Occurrence.tile,Occurrence.localMove,same,piece,
          SourcePiece.moves,frame,next,List.getElem_map]
  · intro ref hr
    cases old : d.choice with
    | some r =>
      have keep : a.choice = some r := by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      have eq : ref = r := Option.some.inj (hr.symm.trans keep)
      subst ref
      left
      rcases oldpast r old with past | self
      · cases r <;> first | trivial | exact lt_trans past hp
      · rw [self,oldref]
        exact hp
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · rw [none] at hr; cases hr
      · exact Or.inr (Option.some.inj (hr.symm.trans fresh))

theorem inherited_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (ex : OutExit word side false) (piece : d.source = .outStation word side false ex.column ex.trace)
    (child : a.source = .outExtra word side false ex) (frame : a.frame = d.frame)
    (keep : a.choice = d.choice) (c p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,bind,past⟩ := before
  refine ⟨href,?_,?_⟩
  · simp only [Occurrence.ChoiceBinding,child,keep]
    cases ch : d.choice with
    | none => trivial
    | some ref =>
      simp only [Occurrence.ChoiceBinding,piece,ch] at bind
      obtain ⟨i,hi,mode,hist⟩ := bind
      refine ⟨i,by have := d.index.isLt; simp only [piece,SourcePiece.moves,List.length_map] at this; omega,mode,?_⟩
      simpa only [frame] using hist
  · intro ref hr
    rw [keep] at hr
    left
    rcases past ref hr with old | self
    · cases ref <;> first | trivial | exact lt_trans old hp
    · rw [self,oldref]
      exact hp

theorem next_trace (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun (Tile.Construction.Passes.Out.Word.outTable side false).base.data 1 word.bits)
    (next : col.val+1 < word.bits.length) :
    ∃ (tr' : OutColumn side false word.bits ⟨col.val+1,next⟩),
      tr'.state = tr.row.t ∧ tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
  let D := cbpData side false
  have wf : D.WF := by change (cbpData side false).WF; rw [even_data]; exact (tab side).base.wf
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side false
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side false).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have key : 4 ≤ D.keyOf tr.state := by rw [M.keyOf_eq]; exact act.2.1
  have rowBound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  have mem : (tr.row.bp,tr.row.t) ∈ D.opts tr.row.s tr.row.b := ((D.mem_rows tr.row).mp tr.row_mem).2
  have targetBound : tr.row.t < D.n := (wf.opts_prop tr.row.s rowBound tr.row.b).2.2 _ mem
  let bit := word.bits[col.val+1]'next
  let row := D.rowOf tr.row.t bit false
  let path := tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem
    tr.source_eq tr.read_eq key (.nil _))
  have path' : Tile.Construction.Select.PrefixEffect.OutputPath D 1 (word.bits.take (col.val+1))
      (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t := by
    rw [List.take_succ_eq_append_getElem]
    exact path
  let tr' : OutColumn side false word.bits ⟨col.val+1,next⟩ :=
    ⟨tr.writtenPrefix ++ [tr.row.bp],tr.row.t,path',row,
      wf.rowOf_mem tr.row.t targetBound bit false,rfl,rfl⟩
  exact ⟨tr',rfl,rfl⟩

/-- Full original even OUT station successor. Each actual raw contact
selects a serial atom, the next column with its original trace, or BTERM's
reset head. Readiness and live-key restrictions are proved internally. -/
theorem even_out_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side false word.bits col) (piece : d.source = .outStation word side false col tr) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (tab side).base.data
  let O := cbpStationOrigin side false word.bits.length col.val
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have nonempty : word.bits ≠ [] := by simpa only [piece,SourcePiece.context] using d.nonemptyWord
  have before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [registered] using (prevOf T c hc p hp).choice_bound
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
  rw [registered] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _ at originalBond
  rcases actual_next T c hc p hp hpar d registered word side col tr piece with normal | reset
  · obtain ⟨out,hpos,htile,hadj,hdir⟩ := normal
    rw [hdir] at originalBond
    have bound : d.index.val < (station D tr.row).length := by
      have h := d.index.isLt
      simpa only [piece,SourcePiece.moves,List.length_map,even_data,station,List.length_map] using h
    by_cases next : d.index.val+1 < (d.source.moves d.frame.turn).length
    · obtain ⟨a,href,hparent,same,frame,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
        intro hit
        simp only [piece,SourcePiece.choiceReached] at hit ⊢
        exact take_choice_mono _ _ _ (by omega) hit)
      have view := view_at a word side col tr (same.trans piece)
      have hnext : d.index.val+1 < (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,even_data,station,List.length_map] using next
      have eqNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
      rw [eqNext] at hpos htile hadj
      have av : (a.position,a.tile) = physicalMove side d.frame O
          ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index,frame] using view
      have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) :=
        av.trans (Prod.ext hpos.symm htile.symm)
      have localA : a.localMove.1 = Position.translate O ((station D tr.row)[d.index.val+1]'hnext).1 := by
        simp only [Occurrence.localMove,same,piece,SourcePiece.moves,even_data,frame,index,
          station,List.getElem_map]
        rfl
      have pred : a.predecessorLocal = d.localMove.1 := by
        simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
          same,frame,Nat.add_sub_cancel,Occurrence.localMove]
        rfl
      have succ := successor_of_node d a (.serial d a same.symm frame.symm index chstep)
        hparent frame pred out (localA ▸ hadj) (by
          have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
          rw [eq]
          exact originalBond)
      exact ⟨a,succ,href,hparent,serial_bound d a word side col tr piece same frame index chstep
        c p hp href before node,node⟩
    · have last : d.index.val+1 = (d.source.moves d.frame.turn).length := by have := d.index.isLt; omega
      have lastS : d.index.val+1 = (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,even_data,station,List.length_map] using last
      have exitNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          D.exitMove false (pos 31 1 0) tr.row := by
        simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
      rw [exitNext] at hpos htile hadj
      have fork := station_last_position d word side col tr piece last
      have notLast : col.val+1 ≠ word.bits.length := by
        intro colLast
        obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
        rw [registered] at free
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
          d word side col tr piece
        rw [hpos]
        simpa only [physicalMove,Data.exitMove,Bool.false_eq_true,ite_false,exitGuard,colLast,decide_true,ite_true,
          show nbr (pos 31 1 0) zp = pos 31 1 1 from by decide] using block
      have nextCol : col.val+1 < word.bits.length := by have := col.isLt; omega
      let col' : Fin word.bits.length := ⟨col.val+1,nextCol⟩
      obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
      obtain ⟨tr',control,written⟩ := next_trace word side col tr
        (active_of_word word side root bay bits) nextCol
      let P := SourcePiece.outStation word side false col' tr'
      have head := (tab side).base.wf.head tr'.row.b tr'.row.bp
      have hlen : 0 < (P.moves d.frame.turn).length := by
        obtain ⟨x,hx,_,_⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side false).head tr'.row.b tr'.row.bp
        have := List.length_pos_of_mem (List.mem_of_mem_head? hx)
        simpa only [P,SourcePiece.moves,List.length_map] using this
      have choice : (none : Option EntryRef).isSome = P.choiceReached 0 := by
        change false = (((cbpData side false).slots tr'.row.b tr'.row.bp).take 1).any _
        have hh : ((cbpData side false).slots tr'.row.b tr'.row.bp).head? =
            some (pos (-1) 1 1,(cbpData side false).luKind,Mode.plain) := by
          simpa only [even_data] using head
        cases hx : (cbpData side false).slots tr'.row.b tr'.row.bp with
        | nil => simp [hx] at hh
        | cons x xs =>
          simp only [hx,List.head?_cons,Option.some.injEq] at hh
          rw [hh]
          rfl
      let a : Occurrence :=
        {ref:=.birth (history.rank c),parent:=d.ref,source:=P,frame:=d.frame,
         frame_eq:=turn,nonemptyWord:=nonempty,index:=⟨0,hlen⟩,choice:=none,choice_eq:=choice}
      rw [List.head?_eq_getElem?] at head
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin side false word.bits.length col'.val) (pos (-1) 1 1),
          renderSelect side false (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,P,Occurrence.localMove,SourcePiece.moves,even_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,P,SourcePiece.moves,List.length_map,even_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans head)
        rw [hx,(tab side).base.wf.tile_lu tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin side false word.bits.length col'.val) (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val side false _ col'.val col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val side false _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
        apply Prod.ext
        · change d.frame.place a.localMove.1 = _
          rw [localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,P,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell side false _ col.val nextCol).symm
      have graph : SourceGraph d a := .join d a (by
          rw [piece]; exact .outNext word side false col col' tr tr' rfl control written)
        rfl last rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a,P])
      have succ := successor_of_node d a graph rfl rfl pred out (localPos ▸ hadj) (by
        have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [eq]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,Tile.Construction.Select.SeamLifts.outgoing_none_bound a c rfl rfl,node⟩
  · obtain ⟨colLast,last,live,hpos,htile,hdir⟩ := reset
    rw [hdir] at originalBond
    let ex : OutExit word side false := ⟨col,colLast,tr,live⟩
    have reached : d.choice.isSome = true :=
      Tile.Construction.Tower.ChoiceCut.outgoing_last_choice d word side false col tr piece last
    let a : Occurrence :=
      {ref:=.birth (history.rank c),parent:=d.ref,source:=.outExtra word side false ex,
       frame:=d.frame,frame_eq:=turn,nonemptyWord:=nonempty,
       index:=⟨0,by simp only [SourcePiece.moves,List.length_singleton]; omega⟩,
       choice:=d.choice,choice_eq:=reached}
    have alocal : a.localMove = (Position.translate O (pos 31 2 0),renderSelect side false (D.head 3)) := by
      have colIndex : col.val = word.bits.length-1 := by omega
      have liveD : (tab side).base.data.keyOf tr.row.t = 3 := by simpa only [even_data] using live
      simp only [a,Occurrence.localMove,SourcePiece.moves,List.getElem_cons_zero,ex,
        even_data,liveD,Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,O,colIndex]
      rfl
    have node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
      apply Prod.ext
      · change d.frame.place a.localMove.1 = _
        rw [alocal]
        exact hpos.symm
      · change a.localMove.2 = _
        rw [alocal]
        exact htile.symm
    have fork := station_last_position d word side col tr piece last
    have pred : a.predecessorLocal = d.localMove.1 := by
      rw [fork]
      simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex]
      have colIndex : col.val = word.bits.length-1 := by omega
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,colIndex]
      rfl
    have adj : nbr d.localMove.1 yp = a.localMove.1 := by
      rw [fork,alocal]
      have step : nbr (pos 31 1 0) yp = pos 31 2 0 := by decide
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using
        congrArg (Position.translate O) step
    have graph : SourceGraph d a := .join d a
      (by rw [piece]; exact .outReset word side false ex) rfl last rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a])
    have succ := successor_of_node d a graph rfl rfl pred yp adj (by
      have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
      rw [eq]
      exact originalBond)
    exact ⟨a,succ,rfl,rfl,inherited_bound d a word side ex piece rfl rfl rfl c p hp rfl before,node⟩

/-- Original even-parity OUT station-parent admission at every column and
local ordinal; the actual raw contact selects its successor internally. -/
theorem raw_even_out_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr)
    (even : odd = false) : Admitted raw c (prevOf T c hc) := by
  subst odd
  obtain ⟨a,succ,self,parent,bound,node⟩ := even_out_station_node T c hc p hp hpar
    d registered word side col tr piece
  have oldref := (prevOf T c hc p hp).choice_bound
  rw [registered] at oldref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.outgoing a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans oldref.1
  · rw [registered]
    exact AuthSourceEdge.outgoing d a succ
  · intro d h
    cases h

end

end Tile.Construction.Head.EvenOutRegistration



end

-- source: Tile.Construction.Odd.OutRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.OutRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (readGuard exitGuard occList)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Select.SeamLifts (Admitted admit_birth)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (station route route_at frame_nbr frame_direction)

open Tile.Construction.Head.EvenOutRegistration (successor_of_node take_choice_mono serial_child)

open Tile.Construction.Passes.Out.ReturnRegistration (prior_mem_Blk reg_cell)

open Tile.Construction.Odd.CbpRegistration.Elbow (odd_data)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The elbow preserves exactly the original state/key/option machine;
no route or stock property of an unelbowed fixture is assumed. -/
theorem source_machine (side : Fin 4) :
    Tile.Construction.Passes.Out.PrefixEffect.SameMachine (cbpData side true)
        (Tile.Construction.Family.Select.oddData side) := by
  exact ⟨rfl,rfl,rfl⟩

theorem rowOf_mem (side : Fin 4) (s : Nat)
    (hs : s < (cbpData side true).n) (b a : Bool) :
    (cbpData side true).rowOf s b a ∈ (cbpData side true).rows := by
  let M := source_machine side
  rw [M.rows_eq]
  have row : (cbpData side true).rowOf s b a = (Tile.Construction.Family.Select.oddData side).rowOf
      s b a := by
    simp only [Data.rowOf,M.pick_eq]
  rw [row]
  exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).rowOf_mem s (M.n_eq ▸ hs) b a

/-- The far-right part of each original symbolic shape consists only of
its high guide and the y=1,z=0 return. No state or stock is evaluated. -/
theorem source_right_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
        (right : 30 ≤ x.1 0) :
    6 ≤ x.1 2 ∨ (x.1 1 = 1 ∧ x.1 2 = 0) := by
  rw [Tile.Construction.Odd.CbpRegistration.Elbow.source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at right
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem positions_transport (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map Prod.fst =
      (((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).map Prod.fst).map
        (Tile.Construction.Odd.CbpRegistration.Elbow.cellMap r.b) := by
  have h := congrArg (fun l => l.map Prod.fst)
    (Tile.Construction.Odd.CbpRegistration.Elbow.map_station side r hr)
  simp only [station,List.map_map,Function.comp_def] at h ⊢
  exact h.symm

/-- Freshness of the original source gives Nodup after spatial surgery.
Injectivity is needed only on actual source cells, where replacement is absent. -/
theorem positions_nodup (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map Prod.fst).Nodup := by
  rw [positions_transport side r hr]
  have old := (List.nodup_append.mp ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).nodup
      r.b r.bp false)).1
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := old)
  intro a b ha hb ne eq
  apply ne
  exact Tile.Construction.Odd.CbpRegistration.Elbow.cellMap_injective r.b a b
    (fun h => Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent side r.b r.bp (h ▸ ha))
    (fun h => Tile.Construction.Odd.CbpRegistration.Elbow.replacement_absent side r.b r.bp (h ▸ hb))
        eq

theorem post_right_slab (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
        (right : 30 ≤ x.1 0) :
    6 ≤ x.1 2 ∨ (x.1 1 = 1 ∧ x.1 2 = 0) := by
  have hp : x.1 ∈ (((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).map
      Prod.fst) :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [positions_transport side r hr] at hp
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  have fixed : Tile.Construction.Odd.CbpRegistration.Elbow.cellMap r.b y.1 = y.1 := by
    unfold Tile.Construction.Odd.CbpRegistration.Elbow.cellMap
    split_ifs with moved
    · have posEq := he
      rw [Tile.Construction.Odd.CbpRegistration.Elbow.cellMap,if_pos moved] at posEq
      have x0 := congrArg (fun p : Position 3 => p 0) posEq
      have bad : x.1 0 = 0 := by
        simpa [Tile.Construction.Odd.CbpRegistration.Elbow.anchor,pos] using x0.symm
      omega
    · rfl
  rw [fixed] at he
  have slab := source_right_slab side r.b r.bp y hy (by simpa only [he] using right)
  simpa only [he] using slab

/-- A reset-cell neighbour in the installed shape is exactly the actual
fork's yp contact. The western elbow cannot create a right-boundary neighbour. -/
theorem reset_position (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (hit : nbr x.1 e = pos 31 2 0) :
    x.1 = pos 31 1 0 ∧ e = yp := by
  have coords := congrArg (fun q : Position 3 => (q 0,q 1,q 2)) hit
  have right : 30 ≤ x.1 0 := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
      AxisSign.coefficient,Pi.single_apply] at coords
    all_goals omega
  have slab := post_right_slab side r hr x hx right
  have dir : e = yp := by
    rcases Tile.Construction.Passes.Cbp.StationLinks.dir_cases e with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals simp [nbr,Position.translate,Direction.step,pos,xm,xp,ym,yp,zm,zp,
      AxisSign.coefficient,Pi.single_apply] at coords
    all_goals rcases slab with high | ⟨y,z⟩ <;> omega
  refine ⟨?_,dir⟩
  rw [dir] at hit
  funext axis
  have c := congrFun hit axis
  fin_cases axis <;> simp [nbr,Position.translate,Direction.step,pos,yp,
    AxisSign.coefficient,Pi.single_apply] at c ⊢ <;> omega

/-- Original complete site evidence excludes every shape tile on the
reset input. This uses the existing exitHeadB sites clause, not orientation. -/
theorem old_reset_extra (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (key : Nat)
    (hf : u ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,[key])) :
    u ∈ (Tile.Construction.Family.Select.oddData side).extras := by
  rcases ((Tile.Construction.Family.Select.oddData side).mem_stock u).mp hu with
      ⟨r,hr,x,hx,rfl⟩ | extra
  · obtain ⟨last,_,_,_,checked⟩ :=
      Tile.Construction.Passes.Cbp.StationLinks.wf_exits
          (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side) false false
    simp only [Data.exitHeadB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at checked
    obtain ⟨⟨⟨_,_⟩,sites⟩,_⟩ := checked
    obtain ⟨⟨cls,selectors⟩,rawFace,val⟩ := Option.map_eq_some_iff.mp hf
    have same : cls = (Tile.Construction.Family.Select.oddData side).resetClass :=
        congrArg Prod.fst val
    have classAt : x.2.1.classAt ym = some (Tile.Construction.Family.Select.oddData
        side).resetClass := by
      simp only [Kind.classAt,rawFace,Option.map_some]
      exact congrArg some same
    have complete := (Tile.Construction.Family.Select.oddData side).complete_of_completeB
      (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).complete
    have site := (complete.slots r.b r.bp x hx ym _ classAt).2
    exact False.elim (sites _ site rfl)
  · exact extra

/-- The five original extras determine both the live key and the complete
head tile; no arbitrary reset state or one-face representative is chosen. -/
theorem extra_reset_head (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).extras) (key : Nat)
    (hf : u ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,[key])) :
    key < 4 ∧ u = (Tile.Construction.Family.Select.oddData side).head key := by
  have extras : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
      fin_cases side <;> rfl
  have reset : (Tile.Construction.Family.Select.oddData side).resetClass = 42 := by
      fin_cases side <;> rfl
  rw [extras] at hu
  rw [reset] at hf
  change u ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
    mk,ym,xm,xp,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst key
  all_goals constructor
  all_goals first | omega | (fin_cases side <;> rfl)

/-- Pure numeric reset classification on the installed elbow stock. The
whole-U* inverse must supply the numeric witness before this is consumed. -/
theorem numeric_reset_receiver (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (e : Direction 3) (label : Label)
    (face : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r e = some label)
    (v : PTile) (stock : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (recv : v e.opposite = some label) (atReset : nbr x.1 e = pos 31 2 0) :
    j+1 = ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).length ∧ e = yp ∧
      (Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t < 4 ∧
      v = (Tile.Construction.Family.Select.oddData side).elbow.head
          ((Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t) := by
  obtain ⟨posEq,rfl⟩ := reset_position side r hr x (List.mem_of_getElem? hx) e atReset
  let xs := (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp
  change xs[j]? = some x at hx
  have bound : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have lastpos := Tile.Construction.Tower.PredCell.cbp_last_slot side true r.b r.bp
  rw [odd_data] at lastpos
  change (xs.getLast?).map Prod.fst = some (pos 31 1 0) at lastpos
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at lastpos
  have nd : (xs.map Prod.fst).Nodup := positions_nodup side r hr
  have current : (xs[j]'bound).1 = pos 31 1 0 := by
    exact (congrArg (fun z : Slot => z.1)
      (Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans hx))).trans posEq
  have idx : j = xs.length-1 := by
    apply (List.Nodup.getElem_inj_iff nd
      (hi := by simpa only [List.length_map] using bound)
      (hj := by simp only [List.length_map]; omega)).mp
    simpa only [List.getElem_map] using current.trans (Option.some.inj lastpos).symm
  have last : j+1 = xs.length := by omega
  obtain ⟨fork,forkAt,_,_,forkFace⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side
      true).last r.b r.bp
  rw [odd_data] at forkAt forkFace
  change xs.getLast? = some fork at forkAt
  have xeq : x = fork := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at forkAt
    rw [idx,List.getElem?_eq_getElem (by omega)] at hx
    exact Option.some.inj (hx.symm.trans forkAt)
  have actual : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r yp =
      some ((Tile.Construction.Family.Select.oddData side).elbow.resetClass,
        [(Tile.Construction.Family.Select.oddData side).elbow.keyOf r.t]) := by
    rw [xeq,Data.tile_apply,forkFace]
    rfl
  have labelEq := Option.some.inj (face.symm.trans actual)
  rw [labelEq] at recv
  change v ym = some ((Tile.Construction.Family.Select.oddData side).resetClass,
      [(Tile.Construction.Family.Select.oddData side).keyOf r.t]) at recv
  obtain ⟨u,hu,transport⟩ := Tile.Construction.Odd.CbpRegistration.Elbow.stock_preimage side v stock
  have untouched : Tile.Construction.Odd.CbpRegistration.Elbow.faceFor
      ((Tile.Construction.Family.Select.oddData side).resetClass,
          [(Tile.Construction.Family.Select.oddData side).keyOf r.t]) ym = ym := by
    unfold Tile.Construction.Odd.CbpRegistration.Elbow.faceFor
    split_ifs <;> rfl
  have oldFace := (transport ym _).mp recv
  rw [untouched] at oldFace
  have extra := old_reset_extra side u hu _ oldFace
  have identity := Tile.Construction.Odd.CbpRegistration.Elbow.extras_transport side u extra
  have whole : v = u := transport.unique identity
  obtain ⟨low,head⟩ := extra_reset_head side u extra _ oldFace
  exact ⟨last,rfl,low,whole.trans head⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- Only the original carried word is extracted from strict-past Tower
ancestry; no productive completion of its OUT bay is asserted. -/
theorem tower_word (T : Tower raw n) (p : history.NonseedOccurrence)
    (hp : history.rank p < n) (d : Occurrence) (registered : (T.1 p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    ∃ (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3),
      word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay := by
  obtain ⟨root,bay,_,_,s,_,idx,i,hAt⟩ :=
    Tile.Construction.Tower.Outputs.outgoingEnvelopeB raw n T p hp d registered
  have kind : d.source.context.kind = .out side true := by rw [piece]; rfl
  obtain ⟨_,_,_,bits⟩ := Tile.Construction.Passes.Out.OutgoingSamePath.at_out_kind hAt kind
  refine ⟨root,bay,?_⟩
  simpa only [piece,SourcePiece.context] using bits

theorem active_of_word (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay) :
    Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits := by
  rw [bits]
  exact Tile.Construction.Passes.Out.Word.word_active side true
      (Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay)
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) _
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)

/-- The prefix's real active endpoint determines every option at its
current read. No option list or source state table is evaluated. -/
theorem trace_opts (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits) :
    (cbpData side true).opts tr.row.s tr.row.b = [(tr.row.bp,tr.row.t)] := by
  let B := Tile.Construction.Passes.Out.Word.outTable side true
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  have rd := (Tile.Construction.Passes.Out.Word.outTable_fact side true).row_det
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps rd
  have path := M.outputPath tr.path
  have scan := ps _ _ _ path
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have det (r : Row) (hr : r ∈ (cbpData side true).rows) (hs : r.s = tr.state) :
      (r.bp,r.t) = (cbpData side true).pick tr.state r.b false := by
    rw [M.pick_eq]
    exact rd _ _ _ path act.2.1 r (M.rows_eq ▸ hr) hs
  have row := det tr.row tr.row_mem tr.source_eq
  let D := cbpData side true
  have wf := Tile.Construction.Passes.Cbp.StationLinks.odd_wf side
  have M0 := source_machine side
  have bound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  have casesOpts := wf.opts_cases tr.row.s (M0.n_eq ▸ bound) tr.row.b
  rw [← M0.opts_eq] at casesOpts
  rcases casesOpts with ⟨a,ha⟩ | ⟨a,b,hab⟩
  · have mem := ((D.mem_rows tr.row).mp tr.row_mem).2
    have eq : (tr.row.bp,tr.row.t) = a := by simpa only [D,ha,List.mem_singleton] using mem
    rw [eq,ha]
  · have all (o : Bool × Nat) (ho : o ∈ D.opts tr.row.s tr.row.b) :
        o = (tr.row.bp,tr.row.t) := by
      let r : Row := ⟨tr.row.s,tr.row.b,o.1,o.2⟩
      have hr : r ∈ D.rows := (D.mem_rows r).mpr ⟨bound,ho⟩
      have eq := det r hr tr.source_eq
      change o = D.pick tr.state tr.row.b false at eq
      exact eq.trans row.symm
    have ab : a = b := (all a (by simp only [D,hab,List.mem_cons,List.mem_singleton]; tauto)).trans
      (all b (by simp only [D,hab,List.mem_cons,List.mem_singleton]; tauto)).symm
    have nd := wf.optsFun_prop tr.row.s tr.row.b
    rw [← M0.opts_eq,hab,ab] at nd
    simp at nd

/-- Final scan equation for the actual trace, without packaging a live
OutExit in order to use a theorem about completed exits. -/
theorem terminal_scan (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits)
    (last : col.val+1 = word.bits.length) :
    (Tile.Construction.Passes.Out.Word.outTable side true).base.data.tableScan 1
        (Tile.Construction.Passes.Out.PrefixEffect.lift word.bits) =
      (tr.row.t,tr.writtenPrefix ++ [tr.row.bp]) := by
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have opts := trace_opts word side col tr active
  have pick := Tile.Construction.Passes.Out.PrefixEffect.pick_of_single opts
  rw [tr.source_eq] at pick
  rw [M.pick_eq] at pick
  have split := Tile.Construction.Passes.Out.Word.split_last word.bits col.val last
  have bits : Tile.Construction.Passes.Out.PrefixEffect.lift word.bits =
      Tile.Construction.Passes.Out.PrefixEffect.lift (word.bits.take col.val) ++
      Tile.Construction.Passes.Out.PrefixEffect.lift [word.bits[col.val]'col.isLt] := by
    rw [← Tile.Construction.Passes.Out.PrefixEffect.lift_append]
    exact congrArg Tile.Construction.Passes.Out.PrefixEffect.lift split
  rw [bits,Data.tableScan_append,scan]
  simp only [Tile.Construction.Passes.Out.PrefixEffect.lift_cons,
      Tile.Construction.Passes.Out.PrefixEffect.lift_nil,Data.tableScan,
    ← tr.read_eq,pick]

/-- An actually receiving live reset key on a last OUT column must be
BTERM. The HALT alternative is eliminated by the contact's live-key fact. -/
theorem last_bterm_key (word : WordVersion) (side : Fin 4)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : Fin 3)
    (bits : word.bits = Tile.Construction.Passes.Out.OutgoingEnvelope.wOut root bay)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (last : col.val+1 = word.bits.length)
    (low : (cbpData side true).keyOf tr.row.t < 4) :
    (cbpData side true).keyOf tr.row.t = 3 := by
  have active := active_of_word word side root bay bits
  have scan := terminal_scan word side col tr active last
  let C := Tile.Construction.Passes.Out.OutgoingEnvelope.cK root bay
  let marks := Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val
      root.content.n (root.content.n+1)
  have dag := Tile.Construction.Transport.BayWord.stage_fan_bdag root.live root.chosen.val
      root.content.n root.chosen.isLt
  have range := (Tile.Construction.Transport.BayWord.chosen_range root).2
  have checked := (Tile.Construction.Passes.Out.Word.word_table side true C
    (Tile.Construction.Passes.Out.OutgoingEnvelope.framed_cK root bay) marks
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ root.chosen.isLt)).2
  have originalBits : word.bits = true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render C marks) := bits
  rw [← originalBits,scan,Tile.Construction.Passes.Out.CarriedWord.out_pass C side marks
      (root.chosen.val+1)
    (Nat.succ_pos _) range dag] at checked
  have live : (cbpData side true).keyOf tr.row.t ∈ (cbpData side true).liveKeys := by
    rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have keys : (Tile.Construction.Passes.Out.Word.outTable side true).base.data.liveKeys =
      [0,1,2,3] := by
    fin_cases side <;> rfl
  split_ifs at checked
  · simpa only [Data.keyOK,kidOut,beq_iff_eq,← M.keyOf_eq] using checked
  · simp only [Data.keyOK,kidOut,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at checked
    apply False.elim
    apply checked
    rw [keys,← M.keyOf_eq]
    simpa only [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys] using live

theorem station_view (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    ((d.source.moves d.frame.turn).map fun m => (d.frame.place m.1,m.2)) =
      (station (Tile.Construction.Family.Select.oddData side).elbow tr.row).map
        (physicalMove side d.frame (cbpStationOrigin side true word.bits.length col.val)) := by
  simp only [piece,SourcePiece.moves,odd_data,station,List.map_map,physicalMove]
  rfl

theorem view_at (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    (d.position,d.tile) = physicalMove side d.frame
      (cbpStationOrigin side true word.bits.length col.val)
      ((station (Tile.Construction.Family.Select.oddData side).elbow tr.row)[d.index.val]'(by
        have h := d.index.isLt
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            h)) := by
  have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
  simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,Option.map_some] at h
  have bound : d.index.val < (station (Tile.Construction.Family.Select.oddData side).elbow
      tr.row).length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using hi
  rw [List.getElem?_eq_getElem bound,Option.map_some] at h
  exact Option.some.inj h

theorem strip_mem (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
        (need : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need)
    (member : need ∈ Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame) :
    need.position ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have stage : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage
      (AuthSource.outgoing d : AuthSource code hcode hseed) =
      some (.outgoing ⟨word,.out side true⟩ d.frame) := by
    simp only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.stage,piece,SourcePiece.context]
  rw [stage]
  exact List.mem_map.mpr ⟨need,(by
    simpa only [Option.elim_some,Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs] using
        member),rfl⟩

theorem station_last_position (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (last : d.index.val+1 = (d.source.moves d.frame.turn).length) :
    d.localMove.1 = Position.translate
      (cbpStationOrigin side true word.bits.length col.val) (pos 31 1 0) := by
  have hl := Tile.Construction.Tower.PredCell.cbp_last_slot side true tr.row.b tr.row.bp
  have hi : d.index.val+1 = ((cbpData side true).slots tr.row.b tr.row.bp).length := by
    simpa only [piece,SourcePiece.moves,List.length_map] using last
  have hx := Tile.Construction.Tower.PredCell.cell_of_last hl d.index.val hi
  simp only [Occurrence.localMove,piece,SourcePiece.moves,List.getElem_map,hx]
  rfl

/-- A previous station fork is actually registered in the strict Tower
past. It is not presumed to lie in the current source's local prefix. -/
theorem producer_occupied (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d :
        AuthSource code hcode hseed).Blk)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos (-1) 1 0))) :
          False := by
  by_cases first : col.val = 0
  · have mem := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
      d word side col tr piece ⟨.parent,d.frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩
      (by simp [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip])
    apply free
    rw [first,Tile.Construction.Tower.PredCell.cbpStationOrigin_zero] at atCell
    rw [atCell]
    simpa only [Position.translate,zero_add,Tile.Construction.Passes.Cbp.StationLinks.tpos] using
        mem
  · have hpn : history.rank p < n := hc ▸ hp
    obtain ⟨a,ha,d0,col0,tr0,reg0,src0,zero,fr0,idx0,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_zero T word side true (history.rank p) p
          hpn rfl
        d registered col tr piece
    obtain ⟨b,hb,prev,col1,tr1,reg1,src1,last,fr1,idx1,_⟩ :=
      Tile.Construction.Passes.Out.StripWriters.out_station_prev T word side true a
        (lt_of_le_of_lt ha hpn) d0 reg0 col0 tr0 src0 zero (by omega)
    apply reg_cell T c hc prev ⟨b,lt_trans hb (lt_of_le_of_lt ha hpn),reg1⟩
    have posPrev := station_last_position prev word side col1 tr1 src1 last
    change prev.frame.place prev.localMove.1 = _
    rw [posPrev,fr1,fr0,atCell]
    congr 1
    have step := Tile.Construction.Tower.PredCell.cbp_next_column_cell side true word.bits.length
        col1.val
      (by have := col.isLt; omega)
    simpa only [show col1.val+1=col.val by omega,Tile.Construction.Passes.Cbp.StationLinks.tpos]
        using step

theorem read_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side true word.bits.length col.val)
      (readGuard tr.row.b)) ∈ (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.read col.val (word.bits.get col),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length
          col.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get col)))⟩ :
            Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,tr.read_eq]
  rfl

theorem exit_occupied (d : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr) :
    d.frame.place (Position.translate (cbpStationOrigin side true word.bits.length col.val)
      (exitGuard (decide (col.val+1=word.bits.length)))) ∈
      (AuthSource.outgoing d : AuthSource code hcode hseed).Blk := by
  have mem : (⟨.exit col.val (decide (col.val+1=word.bits.length)),d.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin word.bits.length
          col.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (col.val+1=word.bits.length))))⟩ :
            Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.strip word d.frame := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange col,by simp⟩
  have blocked := strip_mem (code := code) (hcode := hcode) (hseed := hseed)
    d word side col tr piece _ mem
  convert blocked using 1
  rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  rfl

/-- The nonfinal certificate's reset cell is excluded by the actual
position split, not by an invented occupancy fact at a final column. -/
theorem occupied_excluded (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (free : (history.placement c).position ∉ (AuthSource.outgoing d :
        AuthSource code hcode hseed).Blk)
    (q : Position 3) (notReset : q ≠ pos 31 2 0)
    (occupied : q ∈ (occList tr.row.b false).toFinset ∪
      (((station (Tile.Construction.Family.Select.oddData side).elbow tr.row).take d.index.val).map
          Prod.fst).toFinset)
    (atCell : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) q)) : False := by
  rcases Finset.mem_union.mp occupied with cut | prior
  · simp only [occList,exitGuard,ite_false,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at cut
    rcases cut with rfl | rfl | eq
    · exact producer_occupied T c hc p hp d registered word side col tr piece free atCell
    · apply free
      rw [atCell]
      exact read_occupied d word side col tr piece
    · exact notReset eq
  · apply free
    rw [atCell]
    apply prior_mem_Blk
    obtain ⟨m,hm,hq⟩ := List.mem_map.mp (List.mem_toFinset.mp prior)
    have taken := congrArg (fun l => (l.take d.index.val).map Prod.fst)
      (station_view d word side col tr piece)
    simp only [← List.map_take,List.map_map] at taken
    change _ ∈ (((d.source.moves d.frame.turn).take d.index.val).map
      (Prod.fst ∘ fun m => (d.frame.place m.1,m.2)))
    rw [taken]
    refine List.mem_map.mpr ⟨m,hm,?_⟩
    simp only [Function.comp_apply,physicalMove,Prod.fst,hq]

/-- An actual reset-position contact with its exact numeric receiving
witness yields the full original BTERM tuple. The numeric witness is the
remaining whole-U* inverse interface, not an assumed final raw conclusion. -/
theorem reset_of_numeric (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (x : Slot) (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots tr.row.b
        tr.row.bp)[d.index.val]? = some x)
    (e : Direction 3) (v : PTile)
    (numeric : v ∈ incomingTiles (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
      ((Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 tr.row) e)
    (native : (history.placement c).position = d.frame.place
      (Position.translate (cbpStationOrigin side true word.bits.length col.val) (nbr x.1 e)))
    (other : (history.placement c).tile = renderSelect side true v)
    (direction : (raw.parent c).direction.opposite = d.frame.direction e)
    (atReset : nbr x.1 e = pos 31 2 0) :
    col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp := by
  have hr := tr.row_mem
  rw [odd_data,Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
  obtain ⟨stock,positive⟩ := mem_incomingTiles.mp numeric
  change v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock at stock
  change 0 < physics.bond (v e.opposite) ((Tile.Construction.Family.Select.oddData side).elbow.tile
      x.2.1 tr.row e) at positive
  obtain ⟨label,recv,face,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp positive
  obtain ⟨last,dir,low,whole⟩ := numeric_reset_receiver side tr.row hr d.index.val x hx
    e label face v stock recv atReset
  have colLast : col.val+1 = word.bits.length := by
    by_contra bad
    obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
    rw [registered] at free
    apply free
    have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
      d word side col tr piece
    rw [native,atReset]
    simpa only [exitGuard,bad,decide_false,Bool.false_eq_true,ite_false] using block
  obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
  have live : (cbpData side true).keyOf tr.row.t = 3 :=
    last_bterm_key word side root bay bits col tr colLast (by simpa only [odd_data] using low)
  have head : v = (Tile.Construction.Family.Select.oddData side).elbow.head 3 := by
    have key : (Tile.Construction.Family.Select.oddData side).elbow.keyOf tr.row.t = 3 := by
      simpa only [odd_data] using live
    simpa only [key] using whole
  refine ⟨colLast,?_,live,?_,?_,?_⟩
  · simpa only [piece,SourcePiece.moves,List.length_map,odd_data] using last
  · simpa only [atReset] using native
  · exact other.trans (congrArg (renderSelect side true) head)
  · simpa only [dir] using direction

theorem serial_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (col : Fin word.bits.length) (tr : OutColumn side true word.bits col)
    (piece : d.source = .outStation word side true col tr)
    (same : a.source = d.source) (frame : a.frame = d.frame) (next : a.index.val = d.index.val+1)
    (step : Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep d a)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p)
    (node : (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile)) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,oldbind,oldpast⟩ := before
  refine ⟨href,?_,?_⟩
  · cases old : d.choice with
    | some ref =>
      have keep : a.choice = some ref := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      simp only [Occurrence.ChoiceBinding,piece,old] at oldbind
      simp only [Occurrence.ChoiceBinding,same,piece,keep]
      obtain ⟨i,hi,hm,hbind⟩ := oldbind
      refine ⟨i,by omega,hm,?_⟩
      simpa only [frame] using hbind
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using
                  step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · simp only [Occurrence.ChoiceBinding,none,same,piece]
      · have hit := a.choice_eq
        simp only [fresh,Option.isSome_some,same,piece] at hit
        have miss := d.choice_eq
        simp only [old,Option.isSome_none,piece] at miss
        let xs := (cbpData side true).slots tr.row.b tr.row.bp
        have bound : d.index.val+1 < xs.length := by
          have h := a.index.isLt
          simpa only [same,piece,SourcePiece.moves,List.length_map,next] using h
        have mode : (xs[d.index.val+1]'bound).2.2 = Mode.choice := by
          change true = (xs.take (a.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at hit
          change false = (xs.take (d.index.val+1)).any Tile.Construction.Tower.ChoiceCut.isChoice
              at miss
          rw [next,List.take_succ_eq_append_getElem bound,List.any_append,
            List.any_cons,List.any_nil,Bool.or_false,← miss,Bool.false_or] at hit
          exact of_decide_eq_true hit.symm
        simp only [Occurrence.ChoiceBinding,fresh,same,piece]
        refine ⟨⟨d.index.val+1,bound⟩,Nat.le_of_eq next.symm,mode,?_⟩
        rw [href]
        change history.lookup (history.rank c) = some _
        rw [history.lookup_rank]
        apply congrArg some
        apply node.symm.trans
        simp only [Occurrence.position,Occurrence.tile,Occurrence.localMove,same,piece,
          SourcePiece.moves,frame,next,List.getElem_map]
  · intro ref hr
    cases old : d.choice with
    | some r =>
      have keep : a.choice = some r := by
          simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using step
      have eq : ref = r := Option.some.inj (hr.symm.trans keep)
      subst ref
      left
      rcases oldpast r old with past | self
      · cases r <;> first | trivial | exact lt_trans past hp
      · rw [self,oldref]
        exact hp
    | none =>
      rcases (by simpa only [Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep,old] using
                  step :
          a.choice = none ∨ a.choice = some a.ref) with none | fresh
      · rw [none] at hr; cases hr
      · exact Or.inr (Option.some.inj (hr.symm.trans fresh))

theorem inherited_bound (d a : Occurrence) (word : WordVersion) (side : Fin 4)
    (ex : OutExit word side true) (piece : d.source = .outStation word side true ex.column ex.trace)
    (child : a.source = .outExtra word side true ex) (frame : a.frame = d.frame)
    (keep : a.choice = d.choice) (c p : history.NonseedOccurrence)
    (hp : history.rank p < history.rank c) (href : a.ref = .birth (history.rank c))
    (before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p) :
    (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history c := by
  obtain ⟨oldref,bind,past⟩ := before
  refine ⟨href,?_,?_⟩
  · simp only [Occurrence.ChoiceBinding,child,keep]
    cases ch : d.choice with
    | none => trivial
    | some ref =>
      simp only [Occurrence.ChoiceBinding,piece,ch] at bind
      obtain ⟨i,hi,mode,hist⟩ := bind
      refine ⟨i,by have := d.index.isLt; simp only [piece,SourcePiece.moves,List.length_map]
                      at this; omega,mode,?_⟩
      simpa only [frame] using hist
  · intro ref hr
    rw [keep] at hr
    left
    rcases past ref hr with old | self
    · cases ref <;> first | trivial | exact lt_trans old hp
    · rw [self,oldref]
      exact hp

theorem next_trace (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col)
    (active : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side true).base.data 1 word.bits)
    (next : col.val+1 < word.bits.length) :
    ∃ (tr' : OutColumn side true word.bits ⟨col.val+1,next⟩),
      tr'.state = tr.row.t ∧ tr'.writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
  let D := cbpData side true
  have wf := Tile.Construction.Passes.Cbp.StationLinks.odd_wf side
  have M0 := source_machine side
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side true
  have ps := (Tile.Construction.Passes.Out.Word.outTable_fact side true).path_scan
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at ps
  have scan := ps _ _ _ (M.outputPath tr.path)
  have split : word.bits = word.bits.take col.val ++
      (word.bits[col.val]'col.isLt :: word.bits.drop (col.val+1)) := by
    rw [← List.drop_eq_getElem_cons col.isLt,List.take_append_drop]
  have act := active
  rw [split,Tile.Construction.Passes.Out.PrefixEffect.activeRun_append,scan] at act
  have key : 4 ≤ D.keyOf tr.state := by rw [M.keyOf_eq]; exact act.2.1
  have rowBound : tr.row.s < D.n := ((D.mem_rows tr.row).mp tr.row_mem).1
  have mem : (tr.row.bp,tr.row.t) ∈ D.opts tr.row.s tr.row.b :=
      ((D.mem_rows tr.row).mp tr.row_mem).2
  have targetBound : tr.row.t < D.n := by
    rw [M0.n_eq]
    exact (wf.opts_prop tr.row.s (M0.n_eq ▸ rowBound) tr.row.b).2.2 _
      ((M0.opts_eq tr.row.s tr.row.b) ▸ mem)
  let bit := word.bits[col.val+1]'next
  let row := D.rowOf tr.row.t bit false
  let path := tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem
    tr.source_eq tr.read_eq key (.nil _))
  have path' : Tile.Construction.Select.PrefixEffect.OutputPath D 1 (word.bits.take (col.val+1))
      (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t := by
    rw [List.take_succ_eq_append_getElem]
    exact path
  let tr' : OutColumn side true word.bits ⟨col.val+1,next⟩ :=
    ⟨tr.writtenPrefix ++ [tr.row.bp],tr.row.t,path',row,
      rowOf_mem side tr.row.t targetBound bit false,rfl,rfl⟩
  exact ⟨tr',rfl,rfl⟩

/-- Every original odd OUT trace has its source certificate at the actual
word, without assuming a completed OutExit or a future state. -/
theorem actual_numeric_route (T : Tower raw n) (p : history.NonseedOccurrence)
    (hp : history.rank p < n) (d : Occurrence) (registered : (T.1 p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    RouteOKC (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
      (selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side))
      (occList tr.row.b false).toFinset
      ((route (Tile.Construction.Family.Select.oddData side).elbow tr.row false).map fun m =>
          (m,none)) := by
  obtain ⟨root,bay,bits⟩ := tower_word T p hp d registered word side col tr piece
  have ho := trace_opts word side col tr (active_of_word word side root bay bits)
  have hr := tr.row_mem
  rw [odd_data,Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
  have options : (Tile.Construction.Family.Select.oddData side).opts tr.row.s tr.row.b =
      [(tr.row.bp,tr.row.t)] := by
    rw [← (source_machine side).opts_eq]
    exact ho
  exact Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route side tr.row hr options false
      (by simp)

theorem actual_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    (∃ out : Direction 3,
      let next := (route (Tile.Construction.Family.Select.oddData side).elbow tr.row
          false)[d.index.val+1]'(by
        have hi := d.index.isLt
        simp only [piece,SourcePiece.moves,List.length_map,odd_data] at hi
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega)
      (history.placement c).position = (physicalMove side d.frame
        (cbpStationOrigin side true word.bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin side true word.bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) ∨
    (col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp) := by
  dsimp only
  let D := (Tile.Construction.Family.Select.oddData side).elbow
  let slots := D.slots tr.row.b tr.row.bp
  let O := cbpStationOrigin side true word.bits.length col.val
  have bound : d.index.val < slots.length := by
    have hi := d.index.isLt
    simpa only [piece,SourcePiece.moves,List.length_map,odd_data] using hi
  let x := slots[d.index.val]'bound
  have hx : slots[d.index.val]? = some x := List.getElem?_eq_getElem bound
  have current : (d.position,d.tile) = physicalMove side d.frame O (x.1,D.tile x.2.1 tr.row) := by
    have h := congrArg (fun l => l[d.index.val]?) (station_view d word side col tr piece)
    have hx' : ((Tile.Construction.Family.Select.oddData side).elbow.slots tr.row.b
        tr.row.bp)[d.index.val]? = some x := hx
    simp only [List.getElem?_map,List.getElem?_eq_getElem d.index.isLt,
      station,List.getElem?_map,hx',Option.map_some] at h
    exact Option.some.inj h
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hlocal : d.localMove.1 = Position.translate O x.1 := by
    simp only [Occurrence.localMove,piece,SourcePiece.moves,odd_data,List.getElem_map]
    rfl
  obtain ⟨position,stock,bond,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p
      hp hpar
  rw [registered] at position bond free
  change (history.placement c).position = nbr d.position _ at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at bond
  have tileCurrent : d.tile = renderSelect side true (D.tile x.2.1 tr.row) :=
      congrArg Prod.snd current
  rw [tileCurrent] at bond
  have hr : tr.row ∈ D.rows := by simpa only [odd_data] using tr.row_mem
  obtain ⟨e,he,recv⟩ := Tile.Construction.Odd.CbpRegistration.contact_numeric side tr.row hr
      d.index.val x hx
    (history.placement c).tile (raw.parent c).direction.opposite stock bond
  have dir : d.frame.direction e = (raw.parent c).direction.opposite := by
    rw [frame_direction side d.frame turn]
    exact he.symm
  have native : (history.placement c).position = d.frame.place
      (Position.translate O (nbr x.1 e)) := by
    have curPos : d.position = d.frame.place (Position.translate O x.1) := congrArg Prod.fst current
    rw [position,curPos,← dir,frame_nbr]
  rcases recv with ⟨first,rfl⟩ | ⟨v,hv,other⟩
  · have head := Tile.Construction.Odd.CbpRegistration.Elbow.head side tr.row.b tr.row.bp
    rw [first] at hx
    rw [List.head?_eq_getElem?] at head
    have xhead : x = (pos (-1) 1 1,D.luKind,Mode.plain) :=
      (Option.some.inj (head.symm.trans hx)).symm
    have producer : nbr x.1 zm = pos (-1) 1 0 := by
      rw [xhead]
      change nbr (pos (-1) 1 1) zm = pos (-1) 1 0
      decide
    exact (producer_occupied T c hc p hp d registered word side col tr piece free
      (by simpa only [producer] using native)).elim
  · by_cases reset : nbr x.1 e = pos 31 2 0
    · right
      exact reset_of_numeric T c hc p hp hpar d registered word side col tr piece
        x hx e v hv native other dir.symm reset
    · left
      have cert := actual_numeric_route T p (hc ▸ hp) d registered word side col tr piece
      have hi : d.index.val+1 < (route D tr.row false).length := by
        change d.index.val < (D.slots tr.row.b tr.row.bp).length at bound
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega
      obtain ⟨out,step⟩ := route_at (route D tr.row false) _ cert d.index.val hi
      have cur : (route D tr.row false)[d.index.val]'(by omega) = (x.1,D.tile x.2.1 tr.row) := by
        have opt : (route D tr.row false)[d.index.val]? = some (x.1,D.tile x.2.1 tr.row) := by
          unfold route
          rw [List.getElem?_append_left (by simpa only [station,List.length_map] using bound)]
          simp only [station,List.getElem?_map]
          have hx' : (D.slots tr.row.b tr.row.bp)[d.index.val]? = some x := hx
          rw [hx']
          rfl
        rw [List.getElem?_eq_getElem (by omega)] at opt
        exact Option.some.inj opt
      rw [cur] at step
      have incoming : v ∈
          indexedIncoming (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side)
          (selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side))
          (D.tile x.2.1 tr.row) e := by
        rw [exactAt_selIndex (Tile.Construction.Odd.CbpRegistration.Elbow.numeric_system side) rfl _
            e]
        exact hv
      have forced : e = out := by
        by_contra neq
        rcases step.other e neq with occupied | empty
        · apply occupied_excluded T c hc p hp d registered word side col tr piece free
            (nbr x.1 e) reset _ native
          change _ ∈ (occList tr.row.b false).toFinset ∪
            (((station D tr.row ++ [D.exitMove false (pos 31 1 0) tr.row]).take d.index.val).map
                Prod.fst).toFinset at occupied
          rw [List.take_append_of_le_length (by simpa only [station,List.length_map] using
                                                  Nat.le_of_lt bound)] at occupied
          exact occupied
        · rw [empty] at incoming
          exact Finset.notMem_empty _ incoming
      subst e
      have target : v = ((route D tr.row false)[d.index.val+1]'hi).2 := by
        rw [step.receivers,Entry.tiles] at incoming
        exact Finset.mem_singleton.mp incoming
      refine ⟨out,?_,?_,?_,dir.symm⟩
      · simpa only [physicalMove,Prod.fst,step.position] using native
      · rw [other,target]
      · rw [hlocal]
        have h := congrArg (Position.translate O) step.position
        simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using h

/-- Internal join assembly; the actual receiver theorem must discharge
the exact next tuple before any final raw admission claim. -/
theorem node_of_next (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col tr)
    (nextStep : (∃ out : Direction 3,
      let next := (route (Tile.Construction.Family.Select.oddData side).elbow tr.row
          false)[d.index.val+1]'(by
        have hi := d.index.isLt
        simp only [piece,SourcePiece.moves,List.length_map,odd_data] at hi
        simp only [route,station,List.length_append,List.length_map,List.length_singleton]
        omega)
      (history.placement c).position = (physicalMove side d.frame
        (cbpStationOrigin side true word.bits.length col.val) next).1 ∧
      (history.placement c).tile = renderSelect side true next.2 ∧
      nbr d.localMove.1 out = Position.translate
        (cbpStationOrigin side true word.bits.length col.val) next.1 ∧
      (raw.parent c).direction.opposite = d.frame.direction out) ∨
    (col.val+1=word.bits.length ∧ d.index.val+1=(d.source.moves d.frame.turn).length ∧
      (cbpData side true).keyOf tr.row.t=3 ∧
      (history.placement c).position = d.frame.place
        (Position.translate (cbpStationOrigin side true word.bits.length col.val) (pos 31 2 0)) ∧
      (history.placement c).tile = renderSelect side true
          ((Tile.Construction.Family.Select.oddData side).elbow.head 3) ∧
      (raw.parent c).direction.opposite = d.frame.direction yp)) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  let D := (Tile.Construction.Family.Select.oddData side).elbow
  let O := cbpStationOrigin side true word.bits.length col.val
  have turn : d.frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
    have h := d.frame_eq
    simpa only [piece,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have nonempty : word.bits ≠ [] := by simpa only [piece,SourcePiece.context] using d.nonemptyWord
  have before : (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history p := by
    simpa only [registered] using (prevOf T c hc p hp).choice_bound
  obtain ⟨_,_,originalBond,_⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp
      hpar
  rw [registered] at originalBond
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw d.tile _ _
      at originalBond
  rcases nextStep with normal | reset
  · obtain ⟨out,hpos,htile,hadj,hdir⟩ := normal
    rw [hdir] at originalBond
    have bound : d.index.val < (station D tr.row).length := by
      have h := d.index.isLt
      simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using h
    by_cases next : d.index.val+1 < (d.source.moves d.frame.turn).length
    · obtain ⟨a,href,hparent,same,frame,index,chstep⟩ := serial_child d (.birth (history.rank c)) next (by
        intro hit
        simp only [piece,SourcePiece.choiceReached] at hit ⊢
        exact take_choice_mono _ _ _ (by omega) hit)
      have view := view_at a word side col tr (same.trans piece)
      have hnext : d.index.val+1 < (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            next
      have eqNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          (station D tr.row)[d.index.val+1]'hnext := List.getElem_append_left hnext
      rw [eqNext] at hpos htile hadj
      have av : (a.position,a.tile) = physicalMove side d.frame O
          ((station D tr.row)[d.index.val+1]'hnext) := by simpa only [index,frame] using view
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) :=
        av.trans (Prod.ext hpos.symm htile.symm)
      have localA : a.localMove.1 = Position.translate O
          ((station D tr.row)[d.index.val+1]'hnext).1 := by
        simp only [Occurrence.localMove,same,piece,SourcePiece.moves,odd_data,frame,index,
          station,List.getElem_map]
        rfl
      have pred : a.predecessorLocal = d.localMove.1 := by
        simp only [Occurrence.predecessorLocal,index,show d.index.val+1 ≠ 0 from by omega,
          same,frame,Nat.add_sub_cancel,Occurrence.localMove]
        rfl
      have succ := successor_of_node d a (.serial d a same.symm frame.symm index chstep)
        hparent frame pred out (localA ▸ hadj) (by
          have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
          rw [eq]
          exact originalBond)
      exact ⟨a,succ,href,hparent,serial_bound d a word side col tr piece same frame index chstep
        c p hp href before node,node⟩
    · have last : d.index.val+1 = (d.source.moves d.frame.turn).length := by have := d.index.isLt; omega
      have lastS : d.index.val+1 = (station D tr.row).length := by
        simpa only [piece,SourcePiece.moves,List.length_map,odd_data,station,List.length_map] using
            last
      have exitNext : (route D tr.row false)[d.index.val+1]'(by
          simp only [route,List.length_append,List.length_singleton]; omega) =
          D.exitMove false (pos 31 1 0) tr.row := by
        simp only [route,lastS,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,
            List.getElem_cons_zero]
      rw [exitNext] at hpos htile hadj
      have fork := station_last_position d word side col tr piece last
      have notLast : col.val+1 ≠ word.bits.length := by
        intro colLast
        obtain ⟨_,_,_,free⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
        rw [registered] at free
        apply free
        have block := exit_occupied (code := code) (hcode := hcode) (hseed := hseed)
          d word side col tr piece
        rw [hpos]
        simpa only [physicalMove,Data.exitMove,Bool.false_eq_true,ite_false,exitGuard,colLast,
            decide_true,ite_true,
          show nbr (pos 31 1 0) zp = pos 31 1 1 from by decide] using block
      have nextCol : col.val+1 < word.bits.length := by have := col.isLt; omega
      let col' : Fin word.bits.length := ⟨col.val+1,nextCol⟩
      obtain ⟨root,bay,bits⟩ := tower_word T p (hc ▸ hp) d registered word side col tr piece
      obtain ⟨tr',control,written⟩ := next_trace word side col tr
        (active_of_word word side root bay bits) nextCol
      let P := SourcePiece.outStation word side true col' tr'
      have head := Tile.Construction.Odd.CbpRegistration.Elbow.head side tr'.row.b tr'.row.bp
      have hlen : 0 < (P.moves d.frame.turn).length := by
        obtain ⟨x,hx,_,_⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side true).head
            tr'.row.b tr'.row.bp
        have := List.length_pos_of_mem (List.mem_of_mem_head? hx)
        simpa only [P,SourcePiece.moves,List.length_map] using this
      have choice : (none : Option EntryRef).isSome = P.choiceReached 0 := by
        change false = (((cbpData side true).slots tr'.row.b tr'.row.bp).take 1).any _
        have hh : ((cbpData side true).slots tr'.row.b tr'.row.bp).head? =
            some (pos (-1) 1 1,(cbpData side true).luKind,Mode.plain) := by
          simpa only [odd_data] using head
        cases hx : (cbpData side true).slots tr'.row.b tr'.row.bp with
        | nil => simp [hx] at hh
        | cons x xs =>
          simp only [hx,List.head?_cons,Option.some.injEq] at hh
          rw [hh]
          rfl
      let a : Occurrence :=
        {ref:=.birth (history.rank c),parent:=d.ref,source:=P,frame:=d.frame,
         frame_eq:=turn,nonemptyWord:=nonempty,index:=⟨0,hlen⟩,choice:=none,choice_eq:=choice}
      rw [List.head?_eq_getElem?] at head
      have alocal : a.localMove = (Position.translate
          (cbpStationOrigin side true word.bits.length col'.val) (pos (-1) 1 1),
          renderSelect side true (D.luTile tr.row.t)) := by
        have tstate : tr'.row.s = tr.row.t := tr'.source_eq.trans control
        simp only [a,P,Occurrence.localMove,SourcePiece.moves,odd_data,List.getElem_map]
        have hx : (D.slots tr'.row.b tr'.row.bp)[0]'(by
            have := a.index.isLt
            simpa only [a,P,SourcePiece.moves,List.length_map,odd_data] using this) =
            (pos (-1) 1 1,D.luKind,Mode.plain) :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans head)
        rw [hx,Tile.Construction.Odd.CbpRegistration.Elbow.tile_lu side tr'.row,tstate]
        rfl
      have launchPos : Position.translate
          (cbpStationOrigin side true word.bits.length col'.val) (pos (-1) 1 1) =
          Position.translate O (D.exitMove false (pos 31 1 0) tr.row).1 := by
        have cell : (D.exitMove false (pos 31 1 0) tr.row).1 = pos 31 1 1 := by
          change nbr (pos 31 1 0) zp = pos 31 1 1
          decide
        rw [cell]
        dsimp only [O]
        rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_val side true _ col'.val col'.isLt,
          Tile.Construction.Tower.PredCell.cbpStationOrigin_val side true _ col.val col.isLt]
        funext axis
        fin_cases axis <;> simp [col',Position.translate,pos,Tile.Checker.TreeStock.pos] <;> omega
      have localPos : a.localMove.1 = Position.translate O
          (D.exitMove false (pos 31 1 0) tr.row).1 := by
        rw [alocal,launchPos]
      have node : (a.position,a.tile) = ((history.placement c).position,
          (history.placement c).tile) := by
        apply Prod.ext
        · change d.frame.place a.localMove.1 = _
          rw [localPos]
          exact hpos.symm
        · change a.localMove.2 = _
          rw [alocal]
          exact htile.symm
      have pred : a.predecessorLocal = d.localMove.1 := by
        rw [fork]
        simp only [a,P,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer]
        exact (Tile.Construction.Tower.PredCell.cbp_next_column_cell side true _ col.val
            nextCol).symm
      have graph : SourceGraph d a := .join d a (by
          rw [piece]; exact .outNext word side true col col' tr tr' rfl control written)
        rfl last rfl (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a,
            P])
      have succ := successor_of_node d a graph rfl rfl pred out (localPos ▸ hadj) (by
        have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
        rw [eq]
        exact originalBond)
      exact ⟨a,succ,rfl,rfl,Tile.Construction.Select.SeamLifts.outgoing_none_bound a c rfl rfl,node⟩
  · obtain ⟨colLast,last,live,hpos,htile,hdir⟩ := reset
    rw [hdir] at originalBond
    let ex : OutExit word side true := ⟨col,colLast,tr,live⟩
    have reached : d.choice.isSome = true :=
      Tile.Construction.Tower.ChoiceCut.outgoing_last_choice d word side true col tr piece last
    let a : Occurrence :=
      {ref:=.birth (history.rank c),parent:=d.ref,source:=.outExtra word side true ex,
       frame:=d.frame,frame_eq:=turn,nonemptyWord:=nonempty,
       index:=⟨0,by simp only [SourcePiece.moves,List.length_singleton]; omega⟩,
       choice:=d.choice,choice_eq:=reached}
    have alocal : a.localMove = (Position.translate O (pos 31 2 0),
        renderSelect side true (D.head 3)) := by
      have colIndex : col.val = word.bits.length-1 := by omega
      have liveD : (Tile.Construction.Family.Select.oddData side).elbow.keyOf tr.row.t = 3 := by
          simpa only [odd_data] using live
      simp only [a,Occurrence.localMove,SourcePiece.moves,List.getElem_cons_zero,ex,
        odd_data,liveD,Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,O,colIndex]
      rfl
    have node : (a.position,a.tile) = ((history.placement c).position,
        (history.placement c).tile) := by
      apply Prod.ext
      · change d.frame.place a.localMove.1 = _
        rw [alocal]
        exact hpos.symm
      · change a.localMove.2 = _
        rw [alocal]
        exact htile.symm
    have fork := station_last_position d word side col tr piece last
    have pred : a.predecessorLocal = d.localMove.1 := by
      rw [fork]
      simp only [a,Occurrence.predecessorLocal,dif_pos rfl,SourcePiece.producer,ex]
      have colIndex : col.val = word.bits.length-1 := by omega
      rw [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq,colIndex]
      rfl
    have adj : nbr d.localMove.1 yp = a.localMove.1 := by
      rw [fork,alocal]
      have step : nbr (pos 31 1 0) yp = pos 31 2 0 := by decide
      simpa [nbr,Position.translate,add_assoc,add_left_comm,add_comm] using
        congrArg (Position.translate O) step
    have graph : SourceGraph d a := .join d a
      (by rw [piece]; exact .outReset word side true ex) rfl last rfl
          (by simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice,piece,a])
    have succ := successor_of_node d a graph rfl rfl pred yp adj (by
      have eq : a.tile = (history.placement c).tile := congrArg Prod.snd node
      rw [eq]
      exact originalBond)
    exact ⟨a,succ,rfl,rfl,inherited_bound d a word side ex piece rfl rfl rfl c p hp rfl before,node⟩

/-- Complete original odd OUT station successor with its actual source and choice. -/
theorem odd_out_station_node (T : Tower raw n) (c : history.NonseedOccurrence)
    (hc : history.rank c = n) (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (col : Fin word.bits.length)
    (tr : OutColumn side true word.bits col) (piece : d.source = .outStation word side true col
        tr) :
    ∃ a : Occurrence, SourceSuccessor d a ∧ a.ref = .birth (history.rank c) ∧
      a.parent = d.ref ∧ (AuthSource.outgoing a : AuthSource code hcode hseed).ChoiceBound history
          c ∧
      (a.position,a.tile) = ((history.placement c).position,(history.placement c).tile) := by
  exact node_of_next T c hc p hp hpar d registered word side col tr piece
    (actual_next T c hc p hp hpar d registered word side col tr piece)

theorem raw_odd_out_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr)
    (isOdd : odd = true) : Admitted raw c (prevOf T c hc) := by
  subst odd
  obtain ⟨a,succ,self,parent,bound,node⟩ := odd_out_station_node T c hc p hp hpar
    d registered word side col tr piece
  have oldref := (prevOf T c hc p hp).choice_bound
  rw [registered] at oldref
  refine admit_birth raw c p hp (prevOf T c hc) hpar (.outgoing a) node bound trivial ?_ ?_ ?_
  · change a.parent = .birth (history.rank p)
    exact parent.trans oldref.1
  · rw [registered]
    exact AuthSourceEdge.outgoing d a succ
  · intro d h
    cases h

/-- Both original OUT station parities, with no receiver or activity premise. -/
theorem raw_out_station_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr) :
        Admitted raw c (prevOf T c hc) := by
  cases odd with
  | false =>
    exact Tile.Construction.Head.EvenOutRegistration.raw_even_out_station_admitted raw T c hc p hp
        hpar
      d registered word side false col tr piece rfl
  | true =>
    exact raw_odd_out_station_admitted raw T c hc p hp hpar
      d registered word side true col tr piece rfl

end

end Tile.Construction.Odd.OutRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.OutRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select.Data (readGuard exitGuard occList) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion OutColumn OutExit Occurrence SourcePiece EntryRef cbpData cbpStationOrigin SourceSuccessor SourceGraph PieceJoin) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Head.EvenCbpRegistration (station route) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing d)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (col : Fin word.bits.length)
    (tr : OutColumn side odd word.bits col) (piece : d.source = .outStation word side odd col tr),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Odd.OutRegistration.raw_out_station_admitted_proof
end
