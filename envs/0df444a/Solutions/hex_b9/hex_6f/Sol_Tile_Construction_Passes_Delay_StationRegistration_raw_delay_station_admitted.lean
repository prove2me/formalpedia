-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRegistration.raw_delay_station_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:59:08.963451+00:00
-- url     : https://prove2.me/submissions/e29b3b5a-cfd6-42ed-a289-362308ac8102

import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_95.hex_84.Thm_Tile_Construction_Passes_Delay_StationRoute_wholeStation_route
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_d6.hex_b1.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_F_query_fibre
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_ad.hex_d5.Thm_Tile_Construction_Passes_Delay_StationRegistration_star_station_fibre
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
import Mathlib.Data.List.Chain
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
import Init.Control.Id
import Init.Data.Array.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Sum.Basic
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
import Init.Util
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Ext
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.CoeSort
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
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
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Star.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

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

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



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

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

end Tile.Construction.Passes.Delay.IndexedRoute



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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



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

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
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
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

theorem getElem_zero_of_head (xs : List Pt) (a : Pt)
    (h : xs.head? = some a) (hp : 0 < xs.length) :
    xs[0]'hp = a := by
  cases xs with
  | nil => simp at hp
  | cons q rest => simpa using h

theorem first_prefix_receives (μ : Mode) (p : Parity) (k : DKey)
    (hlive : k.live = true) (x y : Int) :
    prefixTile μ p k x y (firstIndex x y k hlive) ym =
      some (.resetStart μ p (.live k)) := by
  have hh := prefixPoints_head x y k hlive
  unfold prefixTile serialTile prior point firstIndex
  simp only [Fin.val_zero, Nat.zero_eq, ↓reduceIte]
  have hfirst : (prefixPoints x y k)[0]'(prefixPoints_pos x y k hlive) =
      (x,y+2,0) := by
    exact getElem_zero_of_head _ _ hh _
  have hback :
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (x,y+2,0) (x,y+1,0) = ym := by
    have hxPlus : x ≠ x + 1 := by omega
    have hxMinus : x ≠ x - 1 := by omega
    have hyPlus : y + 1 ≠ y + 2 + 1 := by omega
    have hyMinus : y + 1 = y + 2 - 1 := by omega
    have hyPlus' : y + 2 - 1 ≠ y + 2 + 1 := by omega
    simp [Tile.Construction.Passes.Fan.StructuralGuide.toward, hxPlus, hxMinus,
      hyPlus, hyMinus, hyPlus']
  rw [hfirst, hback]
  simp

theorem resetToken_live (s : DState) (hlive : (keyOf s).live = true) :
    resetToken s = .live (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [DKey.live, hk] at hlive
  | idle phase => simp [resetToken, hk]
  | deposit phase bit first final => simp [resetToken, hk]

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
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
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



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

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

end Tile.Construction.Passes.Delay.StationExclusion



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

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- A decimal prefix cannot begin with a nondigit constructor tag. -/
theorem nat_start_ne (n : Nat) (s t : String) (c : Char)
    (hc : c.isDigit = false) :
    toString n ++ s ≠ String.singleton c ++ t := by
  intro h
  have hp := congrArg (fun x : String => x.toList.takeWhile Char.isDigit) h
  have hd : ∀ d ∈ (toString n).toList, d.isDigit := by
    intro d hh
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hh)
  simp only [String.toList_append, String.toList_singleton,
    List.takeWhile_append_of_pos hd, List.singleton_append, List.takeWhile_cons,
    hc, Bool.false_eq_true, ↓reduceIte] at hp
  have he : (toString n).toList = [] := (List.append_eq_nil_iff.mp hp).1
  have hn : (toString n).toList ≠ [] := by simp
  exact hn he

end Tile.Construction.Passes.Delay.SpellingFields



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

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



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

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

theorem noExitWire_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoExitWire (guideTile μ p s i) := by
  intro e g hg hf
  simp only [guideTile] at hf
  split_ifs at hf <;> first
    | exact exitWireLabel_false hf rfl hg
    | contradiction

theorem nativeReturn_exit_blank (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    x.2 e ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noExitWire_nativeReturnPath μ p s b x hp e g hg
  · obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp ht
    cases p <;> simp [evenLoTail,oddLoTail] at hr
    · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]
    · rcases hr with ⟨rfl,rfl⟩
      rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]

theorem noExitWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k)
    (hn : ∀ i, r ≠ .prefix i) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    roleTile μ p k r e ≠ some g := by
  have exclude : ∀ l, isExitWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i => exact False.elim (hn i rfl)
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact exitWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      rcases he with rfl | rfl <;> simp [zm,ym,zp] at hd

/-- On an exit-receiver face, the complete family reduces to reader roles
or keyed prefix roles. Other station/route sources are excluded structurally. -/
theorem exit_wire_source (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock)
    (e : Direction 3) (he : e = zm ∨ e = ym) (g : Label)
    (hg : isExitWire g = true) (hf : t e = some g) :
    (∃ μ p s b r, t = readerTile μ p s b r) ∨
    (∃ (μ : Mode) (p : Parity) (u : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState),
      ∃ i, t = prefixTile μ p (keyOf u.val) 31 0 i) := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hr | hs) | ht) | hg₀) | hfork
    · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
      exact Or.inl ⟨μ,p,s,b,r,(congrArg Prod.snd heq).symm⟩
    · exact False.elim (noExitWire_nativeStorePiece μ p s b (q,t) hs e g hg hf)
    · exact False.elim (nativeReturn_exit_blank μ p s b (q,t) ht e he g hg hf)
    · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg₀
      exact False.elim (noExitWire_guideTile μ p (delta s b).2 i e g hg
        ((congrFun (congrArg Prod.snd heq) e).trans hf))
    · have heq : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [heq] at hf
      rcases he with rfl | rfl <;> simp [forkTile,zm,ym,xm,zp,yp] at hf
  · obtain ⟨⟨⟨μ,p,u⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf u.val) r = t at heq
    by_cases hp : ∃ i, r = .prefix i
    · obtain ⟨i,rfl⟩ := hp
      exact Or.inr ⟨μ,p,u,i,heq.symm⟩
    · exact False.elim (noExitWire_roleTile μ p (keyOf u.val) r
        (by intro i hi; exact hp ⟨i,hi⟩) e he g hg ((congrFun heq e).trans hf))

theorem prefix_reset_decode (μ ν : Mode) (p q : Parity)
    (k target : DKey) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3)
    (hf : prefixTile μ p k 31 0 i e = some (.resetStart ν q (.live target))) :
    μ = ν ∧ p = q ∧ k = target ∧ i.val = 0 := by
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (prefixPoints 31 0 k) i) (prior (prefixPoints 31 0 k) (31,1,0) i)
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hf
      have hh := Label.resetStart.inj (Option.some.inj hf)
      exact ⟨hh.1,hh.2.1,ResetToken.live.inj hh.2.2,hz⟩
    · simp only [hz,↓reduceIte] at hf
      cases k <;> simp [prefixEdge] at hf
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hi : i.val + 1 < (prefixPoints 31 0 k).length
    · simp only [hi,dite_true] at hf
      split_ifs at hf <;> cases k <;> simp [prefixEdge] at hf
    · simp only [hi,dite_false] at hf
      cases k with
      | idle ph => simp [prefixFinal] at hf
      | dormant => simp [prefixFinal] at hf
      | deposit ph bit first final => cases final <;> simp [prefixFinal] at hf

/-- The driver's live reset head is the first actual keyed prefix tile. -/
theorem headTile_eq_first (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    Tile.Construction.Passes.Delay.Driver.headTile μ p next =
      prefixTile μ p (keyOf next) 31 0 (firstIndex 31 0 (keyOf next) hlive) := by
  have hn := prefixPoints_pos 31 0 (keyOf next) hlive
  have hh : (List.finRange (prefixPoints 31 0 (keyOf next)).length).head? =
      some (firstIndex 31 0 (keyOf next) hlive) := by
    rw [List.head?_eq_getElem?]
    simp [List.finRange,List.getElem?_ofFn,firstIndex,hn]
  simp [Tile.Construction.Passes.Delay.Driver.headTile,prefixPiece,List.head?_map,hh]

/-- A live reset key has exactly its source prefix head as receiver on ym.
This is the complete typed DELAY family, not a route-local inventory. -/
theorem delayFamily_reset_fibre (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    delayFamily.fibre ym (some (.resetStart μ p (.live (keyOf next)))) =
      {Tile.Construction.Passes.Delay.Driver.headTile μ p next} := by
  rw [headTile_eq_first μ p next hlive]
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht ym (Or.inr rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [readerTile] at hf <;>
        split_ifs at hf <;> simp_all
    · obtain ⟨hν,hq,hkey,hi⟩ := prefix_reset_decode ν μ q p
        (keyOf u.val) (keyOf next) i ym hf
      subst ν
      subst q
      apply Finset.mem_singleton.mpr
      have aux : ∀ (k k' : DKey) (h : k = k')
          (i : Fin (prefixPoints 31 0 k).length)
          (j : Fin (prefixPoints 31 0 k').length),
          i.val = j.val → prefixTile μ p k 31 0 i = prefixTile μ p k' 31 0 j := by
        intro k k' h
        subst k'
        intro i j hij
        rw [Fin.ext hij]
      exact aux _ _ hkey i (firstIndex 31 0 (keyOf next) hlive) hi
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      right
      exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨next,hlive⟩),.prefix (firstIndex 31 0 (keyOf next) hlive)⟩
    · exact first_prefix_receives μ p (keyOf next) hlive 31 0

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

end Tile.Construction.Passes.Delay.StationRoute



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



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

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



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

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem noAt_nat (n : Nat) : NoAt (toString n) :=
  nat_separator_absent n '@' (by decide)

theorem noAt_append_iff (s t : String) : NoAt (s ++ t) ↔ NoAt s ∧ NoAt t := by
  simp only [NoAt,String.toList_append,List.mem_append,not_or]

theorem noAt_mode (μ : Mode) : NoAt (modeSpell μ) := by
  cases μ <;> unfold NoAt modeSpell <;> decide

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p <;> unfold NoAt paritySpell <;> decide

theorem noAt_bit (b : Bool) : NoAt (bitSpell b) := by
  cases b <;> unfold NoAt bitSpell <;> decide

theorem noAt_key (k : DKey) : NoAt (keySpell k) := by
  cases k with
  | idle ph =>
    simp only [keySpell,noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | dormant => unfold NoAt keySpell; decide
  | deposit ph bit first final =>
    simp only [keySpell,noAt_append_iff,noAt_nat,noAt_bit,and_true]
    cases first <;> cases final <;> unfold NoAt <;> decide

theorem noAt_resetToken (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) := by
  cases token with
  | live k => exact noAt_key k
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle ph =>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
      unfold NoAt; decide
    | output ph first held seen =>
      cases seen <;> cases held <;>
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,
            Bool.false_eq_true,↓reduceIte]
      all_goals first
      | (unfold NoAt; decide)
      | (simp only [noAt_append_iff,noAt_nat,and_true]
         cases first <;> unfold NoAt <;> decide)

theorem noAt_reset (μ : Mode) (p : Parity) (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p token) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_resetToken,and_true]
  unfold NoAt; decide

theorem noAt_tail (μ : Mode) (p : Parity) (k : DKey) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_key,and_true]
  unfold NoAt; decide

theorem modeSpell_injective : Function.Injective modeSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [modeSpell]

theorem paritySpell_injective : Function.Injective paritySpell := by
  intro a b h; cases a <;> cases b <;> simp_all [paritySpell]

theorem bitSpell_injective : Function.Injective bitSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSpell]

theorem flags_injective (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) : f = f' ∧ z = z' := by
  cases f <;> cases z <;> cases f' <;> cases z' <;> simp_all

theorem keySpell_deposit_reflect (m n : Nat) (b c f g z w : Bool)
    (h : keySpell (.deposit m b f z) = keySpell (.deposit n c g w)) :
    m = n ∧ b = c ∧ f = g ∧ z = w := by
  have hblit : "b" = String.singleton 'b' := by decide
  have h0 : toString m ++ String.singleton 'b' ++
        (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString n ++ String.singleton 'b' ++
        (bitSpell c ++ ((if g then "F" else "") ++ (if w then "Z" else ""))) := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hblit,String.append_assoc] using h
  obtain ⟨hm,ht⟩ := nat_field_inj 'b' (by decide) _ _ _ _ h0
  obtain ⟨hb,hfz⟩ := string_fixed_prefix_inj (bitSpell b) _ (bitSpell c) _
    (by cases b <;> cases c <;> decide) ht
  obtain ⟨hf,hz⟩ := flags_injective f z g w hfz
  exact ⟨hm,bitSpell_injective hb,hf,hz⟩

theorem keySpell_deposit_ne_dormant (ph : Nat) (bit first final : Bool) :
    keySpell (.deposit ph bit first final) ≠ keySpell .dormant := by
  intro h
  have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
  have h0 : toString ph ++ ("b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else "")) =
      String.singleton 'o' ++ "rmant" := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hlit,String.append_assoc] using h
  exact nat_start_ne ph _ "rmant" 'o' (by decide) h0

theorem keySpell_idle_ne_deposit (m n : Nat) (bit first final : Bool) :
    keySpell (.idle m) ≠ keySpell (.deposit n bit first final) := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_idle_ne_dormant (m : Nat) :
    keySpell (.idle m) ≠ keySpell .dormant := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle m =>
    cases b with
    | idle n =>
      apply congrArg DKey.idle
      apply Nat.repr_injective
      exact (String.append_right_inj "DLYi").mp h
    | deposit n bit first final => exact False.elim (keySpell_idle_ne_deposit m n bit first final h)
    | dormant => exact False.elim (keySpell_idle_ne_dormant m h)
  | deposit m bit first final =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_deposit n m bit first final h.symm)
    | deposit n bit' first' final' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := keySpell_deposit_reflect m n bit bit' first first' final final' h
      rfl
    | dormant => exact False.elim (keySpell_deposit_ne_dormant m bit first final h)
  | dormant =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_dormant n h.symm)
    | deposit n bit first final => exact False.elim (keySpell_deposit_ne_dormant n bit first
        final h.symm)
    | dormant => rfl

/-- Every dormant-token branch has a distinct source constructor head.
Only live targets are reflected; no injectivity of arbitrary dormant
tokens is asserted. -/
theorem dormantStem_ne_live (tail : String) (k : DKey) (hk : k.live = true) :
    "DLYdormant" ++ tail ≠ keySpell k := by
  cases k with
  | dormant => simp [DKey.live] at hk
  | idle ph =>
    intro h
    have hh := congrArg (fun s : String => s.toList.take 4) h
    simp [keySpell,String.toList_append] at hh
  | deposit ph bit first final =>
    intro h
    have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
    have h0 : toString ph ++ ("b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")) =
        String.singleton 'o' ++ ("rmant" ++ tail) := by
      apply (String.append_right_inj "DLYd").mp
      simpa only [keySpell,hlit,String.append_assoc] using h.symm
    exact nat_start_ne ph _ _ 'o' (by decide) h0

theorem invalidStem_ne_key (k : DKey) : "INVALID-DORMANT-STATE" ≠ keySpell k := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 1) h
  cases k <;> simp [keySpell,String.toList_append] at hh

theorem dormantToken_ne_live (s : DState) (k : DKey) (hk : k.live = true) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) ≠ keySpell k := by
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
        ↓reduceIte] using invalidStem_ne_key k
  | output ph first held seen =>
    cases seen <;> cases held <;>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
    all_goals first
    | exact invalidStem_ne_key k
    | (simpa only [String.append_assoc] using
        dormantStem_ne_live (toString ph.val ++ (if first then "F" else "")) k hk)
    | (have hlit : "DLYdormantFZ" = "DLYdormant" ++ "FZ" := by decide
       rw [hlit]
       exact dormantStem_ne_live "FZ" k hk)

theorem resetToken_eq_live (t : ResetToken) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t = keySpell k) :
        t = .live k := by
  cases t with
  | live k' => exact congrArg ResetToken.live (keySpell_injective h)
  | dormant s => exact False.elim (dormantToken_ne_live s k hk h)

theorem resetSpell_live_reflect (μ ν : Mode) (p q : Parity) (t : ResetToken) (k : DKey)
    (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t =
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell ν q (.live k)) :
    μ = ν ∧ p = q ∧ t = .live k := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]~") (modeSpell μ)
    ("c43-r1-reset-start[" ++ paritySpell q ++ "," ++ keySpell k ++ "]~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("," ++ Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell
      t) =
      paritySpell q ++ ("," ++ keySpell k) := by
    apply (String.append_right_inj "c43-r1-reset-start[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "]~").mp hbody
  obtain ⟨hpar,htok⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    resetToken_eq_live t k hk ((String.append_right_inj ",").mp htok)⟩

theorem tailSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l .tailFork) : μ = ν ∧ p = q ∧ k =
          l := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]" ++ "#" ++ keySpell k ++ "~") (modeSpell μ)
    ("c43-r1-reset-tail-fork[" ++ paritySpell q ++ "]" ++ "#" ++ keySpell l ++ "~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("]" ++ ("#" ++ keySpell k)) =
      paritySpell q ++ ("]" ++ ("#" ++ keySpell l)) := by
    apply (String.append_right_inj "c43-r1-reset-tail-fork[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hkey⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    keySpell_injective ((String.append_right_inj "#").mp ((String.append_right_inj "]").mp hkey))⟩

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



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

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

theorem U5_fibre_query (q : Query) (j : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q j)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q j)) :=
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq e _
    (fun k p _ => query_ne_oldFork q j k p e)
    (fun k p _ => query_ne_seamFork q j k p e)

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem query_char_zero (q : Query) : (querySpell q).toList[0]? = some 'c' := by
  cases q <;>
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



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

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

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

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem noAt_firstWord (b : Bool) : NoAt (if b then "first" else "middle") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_routePort (p : Parity) (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,noAt_firstWord,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_route (μ : Mode) (p : Parity) (key : DKey)
    (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p key port) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  simp only [noAt_append_iff,noAt_routePort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_querySpell (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) :
    NoAt (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q) := by
  cases q with
  | reset μ p token => exact noAt_reset μ p token
  | tail μ p key => exact noAt_tail μ p key
  | excursion μ p ph b f z n => exact noAt_route μ p (.deposit ph b f z) (.excursionEdge n)

theorem dly_render_query_reflect (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q r) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q ∧
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g)).2 = r := by
  apply Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ _
    (noAt_taggedSpell g) (noAt_querySpell q)
  exact h

/-- Decimal edge indices and complete control keys are decoded symbolically;
the old excursion signature has no bounded-index or scheduled-row premise. -/
theorem excursionSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey) (m n : Nat)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge m) =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l (.excursionEdge n)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l := by
  obtain ⟨hbody,hmode⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
      toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++ "," ++
      toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        ("," ++ toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            k) =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++
        ("," ++ toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
    apply (String.append_right_inj "c43-r1-edge[dlyx,").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hrest⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) _
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  have hnum : toString m ++ String.singleton ']' ++ ("#" ++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
      toString n ++ String.singleton ']' ++
          ("#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l) := by
    have hlit : "]" = String.singleton ']' := rfl
    have hrest' : "," ++
        (toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
        "," ++ (toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
      simpa only [String.append_assoc] using hrest
    have he := (String.append_right_inj ",").mp hrest'
    simpa only [hlit,String.append_assoc] using he
  obtain ⟨hm,hkey⟩ := Tile.Construction.Passes.Delay.SpellingFields.nat_field_inj ']' (by decide) m
      n _ _ hnum
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,hm,
    keySpell_injective ((String.append_right_inj "#").mp hkey)⟩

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

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem typed_prefix_no_dormant (μ ν : Mode) (p q : Parity) (k : DKey) (s : DState)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e ≠
      some (.resetStart ν q (.dormant s)) := by
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p
        k)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k) i
        (.resetStart ν q (.dormant s))
  · simp
  · intro n
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
  · intro d l hf he
    cases k with
    | idle ph => cases hf; cases he
    | dormant => cases hf
    | deposit ph bit first final =>
      cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hf <;>
        cases hf <;> cases he

/-- No dormant token is a live prefix input; the source station's dormant
reset emission is on yp, outside this receiving face. -/
theorem typed_dormant_reset_empty (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre ym
        (some (.resetStart μ p (.dormant s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t hs ym (Or.inr rfl)
    (.resetStart μ p (.dormant s)) rfl hf with
    ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
  · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at hf <;>
      split_ifs at hf <;> simp_all
  · exact typed_prefix_no_dormant ν μ q p (keyOf u.val) s i ym hf

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> ((repeat (first | apply sourcePrefix_append | decide)))

theorem dly_lo_head (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (dly_state_prefix s)
  have he : (Parity.even == Parity.even) = true := rfl
  have ho : (Parity.odd == Parity.even) = false := rfl
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,ho,↓reduceIte,ht,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals ((
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem dly_north_head (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n => exact dly_lo_head μ p s n
  | _ => dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
         ((
             (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))))

theorem other_dly_head (g : Tile.Construction.Passes.Delay.Core.Label) (hg : OtherDly g) :
    Head (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact dly_north_head μ port
  | guide μ p s port =>
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> ((
                                                                           (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))))
  | excursion μ p s b =>
    change Head "UNUSED-EXCURSION-LABEL"
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | west g =>
    rcases g with ⟨μ,p,k,port⟩
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> ((
                                                                         (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))))
  | route μ p k port =>
    cases port <;> try exact False.elim hg
    all_goals dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart μ p t => exact False.elim hg
  | gate μ p => exact False.elim hg

theorem dly_boundary_cases (g : Tile.Construction.Passes.Delay.Core.Label) (hg : ¬ OtherDly g) :
    (∃ μ p t, g = .resetStart μ p t) ∨
    (∃ μ p k, g = .route μ p k .tailFork) ∨
    (∃ μ p k n, g = .route μ p k (.excursionEdge n)) ∨
    (∃ μ p, g = .gate μ p) := by
  cases g with
  | resetStart μ p t => exact Or.inl ⟨μ,p,t,rfl⟩
  | gate μ p => exact Or.inr (Or.inr (Or.inr ⟨μ,p,rfl⟩))
  | route μ p k port =>
    cases port with
    | tailFork => exact Or.inr (Or.inl ⟨μ,p,k,rfl⟩)
    | excursionEdge n => exact Or.inr (Or.inr (Or.inl ⟨μ,p,k,n,rfl⟩))
    | _ => exact False.elim (hg trivial)
  | _ => exact False.elim (hg trivial)

theorem reset_chars (μ : Mode) (p : Parity) (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[13]? =
        some 's' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem tail_chars (μ : Mode) (p : Parity) (k : DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[13]? =
        some 't' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem excursion_char (μ : Mode) (p : Parity) (k : DKey) (n : Nat) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge n)).toList[7]? =
        some 'e' := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  repeat (apply char_append)
  decide

theorem dly_reset_live_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.reset μ p (.live k)) r) :
    g = .resetStart μ p (.live k) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p (.live k)) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p (.live k))) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · obtain ⟨hν,hq,ht⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect ν μ q p t k
        hk hb
      subst ν; subst q; subst t
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p (.live k)).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p (.live k)).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p (.live k)).1] at hc
      contradiction

theorem dly_tail_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.tail μ p k) r) :
    g = .route μ p k .tailFork ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.tail μ p k) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.tail μ p k)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).2,(tail_chars μ p k).2] at hc
      contradiction
    · obtain ⟨hν,hq,hk⟩ := Tile.Construction.Passes.Delay.DepositBoundaryEncoding.tailSpell_reflect
        ν μ q p l k hb
      subst ν; subst q; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(tail_chars μ p k).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(tail_chars μ p k).1] at hc
      contradiction

theorem dly_excursion_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.excursion μ p ph b f z n) r) :
    g = .route μ p (.deposit ph b f z) (.excursionEdge n) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
    (.excursion μ p ph b f z n) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query
      (query_stem (.excursion μ p ph b f z n)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,m,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · obtain ⟨hν,hq,hm,hl⟩ := Tile.Construction.Passes.Delay.DepositSignature.excursionSpell_reflect
        ν μ q p l (.deposit ph b f z) m n hb
      subst ν; subst q; subst m; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction

theorem dly_reset_shape (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.reset μ p token) r) :
    ∃ ν q t, g = .resetStart ν q t ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p token) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p token)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · exact ⟨ν,q,t,rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p token).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p token).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p token).1] at hc
      contradiction

theorem prefix_reset_key_eq (μ ν : Mode) (p q : Parity) (k target : DKey)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3)
    (h : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e =
      some (.resetStart ν q (.live target))) : k = target := by
  obtain hin | hout | hfinal :=
                          Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
        (.resetStart μ p (.live k))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p k)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k)
    i e (.resetStart ν q (.live target)) h
  · obtain ⟨_,hg⟩ := hin
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hg
      exact Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    · simp only [hz,↓reduceIte] at hg
      cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · obtain ⟨_,_,hg⟩ := hout
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · cases k with
    | idle ph => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | dormant => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | deposit ph bit first final =>
      cases final <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hfinal

theorem typed_reset_receiver_live (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : t ym = some (.resetStart μ p token)) :
    ∃ k, token = .live k ∧ k.live = true := by
  cases token with
  | dormant s =>
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,h⟩
    rw [typed_dormant_reset_empty μ p s] at hm
    exact False.elim (Finset.notMem_empty t hm)
  | live k =>
    refine ⟨k,rfl,?_⟩
    rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t ht ym (Or.inr rfl)
      (.resetStart μ p (.live k)) rfl h with
      ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at h <;>
        split_ifs at h <;> simp_all
    · have hk := prefix_reset_key_eq ν μ q p (keyOf u.val) k i ym h
      exact hk ▸ u.property

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

/-- A symbolic label preimage transports the complete physical fibre,
including the component frame and the query frame independently. -/
theorem dly_fibre_mem_iff (q : Query) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hpre : ∀ (a : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4),
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j = framedQuery q r →
          a = g ∧ j = r)
    (hlabel : ∀ r, Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r =
        framedQuery q r)
    (j r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (framedQuery q r)) ↔
    j = r ∧ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      dlyRenderedTile j u = t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
    rw [dlyRenderedTile_face] at hf
    obtain ⟨a,ha,hspell⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rfl,rfl⟩ := hpre a j r hspell
    refine ⟨rfl,u,Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,?_⟩,rfl⟩
    simpa only [Equiv.symm_apply_apply] using ha
  · rintro ⟨rfl,u,hu,rfl⟩
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    refine ⟨(dlyComponent_mem j _).mpr ⟨u,hs,rfl⟩,?_⟩
    simp only [dlyRenderedTile_face,Equiv.symm_apply_apply,hf,Option.map_some,hlabel]

theorem dly_reset_live_fibre (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
    if j = r then
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} else ∅ := by
  classical
  ext t
  rw [dly_fibre_mem_iff (.reset μ p (.live (keyOf s))) (.resetStart μ p (.live (keyOf s)))
    (fun a j r h => dly_reset_live_preimage a j r μ p (keyOf s) hs h)
    (fun r => Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset μ p
        (.live (keyOf s)) r),
    Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_reset_fibre μ p s hs]
  by_cases hj : j = r
  · subst j
    simp only [ite_true,Finset.mem_singleton,exists_eq_left,and_self,true_and]
    exact eq_comm
  · simp only [hj,ite_false,Finset.notMem_empty,false_and]

/-- Dormant queries remain empty on the reset receiving face even when
the source and query frames are initially unrelated. -/
theorem dly_dormant_reset_empty (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
  rw [dlyRenderedTile_face] at hf
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨ν,q,token,rfl,rfl⟩ := dly_reset_shape g j r μ p (.dormant s) hspell
  simp only [Equiv.symm_apply_apply] at hg
  obtain ⟨k,rfl,hk⟩ := typed_reset_receiver_live u hu ν q token hg
  obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
    (.resetStart ν q (.live k)) j j (.reset μ p (.dormant s)) hspell
  obtain ⟨_,_,hbad⟩ :=
      Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
    μ ν p q (.dormant s) k hk hb.symm
  cases hbad

theorem dlyRendered_not_E (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hno : ∀ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat),
      t e ≠ some (.route μ p (.deposit ph b f z) (.excursionEdge n))) :
    dlyRenderedTile j t ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,μ,p,ph,b,f,z,n,r,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  rw [dlyRenderedTile_face] at he
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl,_⟩ := dly_excursion_preimage g j r μ p ph b f z n hspell
  exact hno _ μ p ph b f z n hg

theorem idle_head_survives (j : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  apply dlyRendered_not_E
  intro e ν q phase b f z n h
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 (keyOf s)) (31,1,0)
    (.resetStart μ p (.live (keyOf s)))
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive)
    (.route ν q (.deposit phase b f z) (.excursionEdge n))
    (by simp)
        (by intro n; simp [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]) ?_ e
        h
  intro d g hf he
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,Option.some.injEq,
      Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl⟩ := hf
  cases he

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

/-- This does not assume that the queried old spelling occurs in stock.
It therefore also covers the empty dormant and final boundary queries. -/
theorem fresh_ne_query (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (q : Query) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠ framedQuery q r := by
  intro h
  have hh := freshRendered_first a j
  rw [framedQuery,render_eq_frame] at h
  rw [h,frame_char (querySpell q) r 0 'c' (query_char_zero q)] at hh
  contradiction

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem newPoints_congr (a b : Params) (hk : key a = key b) :
    newPoints a = newPoints b := by
  dsimp only [newPoints]
  rw [hk]

theorem point_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (i : Fin xs.length) (j : Fin ys.length) (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i =
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.point ys j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem prior_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (i : Fin xs.length)
        (j : Fin ys.length)
    (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior ys producer j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem newInputFace_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    newInputFace a i = newInputFace b j := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (prior_congr _ _ (newPoints_congr a b hk) _ i j hi)

/-- Control witnesses are retained in Params, but physical value
congruence needs only the data actually printed in the fresh labels. -/
theorem newTaggedTile_congr (a b : Params)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTaggedTile a ia = newTaggedTile b ib := by
  have hpts := newPoints_congr a b hk
  have hlen := congrArg List.length hpts
  have hf (n : Nat) : fields a n = fields b n := by
    unfold fields
    rw [hμ,hp,hk]
  have ht (m n : Nat) (hmn : m = n) : freshTag a m = freshTag b n := by
    subst n
    exact congrArg (fun f => (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f,
                                (0 : Fin 4))) (hf m)
  have hin : newInput a ia = newInput b ib := by
    unfold newInput
    rw [hi]
    split_ifs
    · rw [hμ,hp,hk]
    · exact ht _ _ rfl
  have hout : newOutput a ia = newOutput b ib := by
    have hh : ia.val+1 < (newPoints a).length ↔ ib.val+1 < (newPoints b).length := by
      rw [hi,hlen]
    unfold newOutput
    by_cases ha : ia.val+1 < (newPoints a).length
    · have hb := hh.mp ha
      rw [dif_pos ha,dif_pos hb]
      apply congrArg some
      apply Prod.ext
      · exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point_congr _ _ hpts ia ib hi)
          (point_congr _ _ hpts ⟨ia.val+1,ha⟩ ⟨ib.val+1,hb⟩ (by dsimp; omega))
      · exact ht _ _ hi
    · have hb : ¬ ib.val+1 < (newPoints b).length := fun h => ha (hh.mpr h)
      rw [dif_neg ha,dif_neg hb,hμ,hp,hk]
  unfold newTaggedTile
  rw [newInputFace_congr a b ia ib hk hi,hin,hout]

theorem newTile_congr (a b : Params) (j : Fin 4)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTile a j ia = newTile b j ib := by
  exact congrArg (renderTile j) (newTaggedTile_congr a b ia ib hμ hp hk hi)

theorem newInputFace_first (a : Params) : newInputFace a (firstIndex a) = ym := by
  obtain ⟨rest,hr⟩ := newPoints_start a
  simp [newInputFace,firstIndex,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hr,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem newTile_first_input (a : Params) (j : Fin 4) :
    newTile a j (firstIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        ym) =
      some (framedQuery (.reset a.1 a.2.1 (.live (key a))) j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply]
  rw [← newInputFace_first a]
  simp only [newTaggedTile,serialPort_input,newInput,firstIndex,ite_true]
  exact congrArg some (Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset a.1
      a.2.1 (.live (key a)) j)

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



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

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

theorem dly_query_frame (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4) (q : Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery q r) : j = r := by
  cases q with
  | reset μ p token => obtain ⟨_,_,_,_,hj⟩ := dly_reset_shape g j r μ p token h; exact hj
  | tail μ p key => exact (dly_tail_preimage g j r μ p key h).2
  | excursion μ p ph b f z n => exact (dly_excursion_preimage g j r μ p ph b f z n h).2

theorem dly_component_query_frame (j r : Fin 4) (q : Query) (t : PhysicalTile 3 String)
    (ht : t ∈ (dlyComponent j).stock) (e : Direction 3)
    (h : t e = some (framedQuery q r)) : j = r := by
  obtain ⟨u,_,rfl⟩ := (dlyComponent_mem j t).mp ht
  rw [dlyRenderedTile_face] at h
  obtain ⟨g,_,hg⟩ := Option.map_eq_some_iff.mp h
  exact dly_query_frame g j r q hg

/-- Every actual old boundary query is supported only in its normalized
DELAY component frame, after all catalogue families have been classified. -/
theorem U0_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).1 q r e
      have hm : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre e
          (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_query_fibre] at hm
      obtain ⟨hd,hg⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
      obtain rfl := dly_component_query_frame j r q t hd e hg
      exact hm
  · intro ht
    have hm : t ∈ (Tile.Construction.Family.F0.family r).fibre e (some (framedQuery q r)) := by
      rw [F_query_fibre]
      exact ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Family.mem_fibre
        (F := Tile.Construction.Family.F0.family r) (t := t)).mp hm
    exact (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
      ⟨(Tile.Construction.Family.Inventory.mem_stock (I :=
          Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
        ⟨Tile.Construction.Labels.Inventory.Fam.f r,hs⟩,hface⟩

theorem U5_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.U5_fibre_query,U0_query_fibre]

theorem U5_reset_live_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  rw [U5_query_fibre,dly_reset_live_fibre r r μ p s hs]
  simp

theorem U5_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [U5_query_fibre,dly_dormant_reset_empty]

theorem deposit_head_deleted (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (ph : Nat) (b f z : Bool) (hk : keyOf s = .deposit ph b f z) :
    dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  let a : Tile.Construction.Passes.Delay.DepositRepairStock.Params := (μ,p,⟨s,ph,b,f,z,hk⟩)
  apply (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,r,Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive,
      rfl⟩

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

theorem final_no_reset (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    l ≠ .resetStart μ p token := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp

/-- The new deposit head is the complete fresh-prefix receiver of its
live reset label. Control witnesses with the same printed key coalesce. -/
theorem N_reset_fibre (a : Params) (r : Fin 4) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
    obtain ⟨b,j,i,rfl⟩ := (mem_N_iff t).mp hs
    rcases newTile_boundary_or_fresh b j i _ _ hface with
      ⟨hi,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
    · obtain ⟨hg,hj⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        (.resetStart b.1 b.2.1 (.live (key b))) j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      have heq : b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ key b = key a := by
        simpa only [Tile.Construction.Passes.Delay.Core.Label.resetStart.injEq,
          Tile.Construction.Passes.Delay.Core.ResetToken.live.injEq] using hg
      subst j
      exact Finset.mem_singleton.mpr
        (newTile_congr b a r i (firstIndex a) heq.1 heq.2.1 heq.2.2 hi)
    · exact False.elim (fresh_ne_query (fields b n) j r
        (.reset a.1 a.2.1 (.live (key a))) hfresh.symm)
    · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        l j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      exact False.elim (final_no_reset b d l hf _ _ _ hg)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (mem_newFibre _ _ _).mpr
    exact ⟨(mem_N_iff _).mpr ⟨a,r,firstIndex a,rfl⟩,newTile_first_input a r⟩

theorem N_idle_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (ph : Nat) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (.idle ph))) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p (.idle ph) rfl hspell.symm
    have hk : key a = .idle ph :=
      Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    obtain ⟨phase,b,f,z,hdep⟩ := key_deposit a
    rw [hk] at hdep
    cases hdep
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.live (.idle ph))) hfresh.symm
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage l j r μ
      p (.idle ph) rfl hspell.symm
    exact final_no_reset a d l hf μ p (.live (.idle ph)) hg

theorem N_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
      (.resetStart a.1 a.2.1 (.live (key a))) j r (.reset μ p (.dormant s)) hspell.symm
    obtain ⟨_,_,hbad⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
      μ a.1 p a.2.1 (.dormant s) (key a) (key_live a) hb.symm
    cases hbad
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.dormant s)) hfresh.symm
  · obtain ⟨ν,q,token,hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_shape l j r
      μ p (.dormant s) hspell.symm
    exact final_no_reset a d l hf ν q token hg

theorem star_singleton_retained (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String)
    (hold : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g = {t})
        (hsurvive : t ∉ E)
    (hnew : newFibre e g = ∅) : starInventory.fibre e g = {t} := by
  rw [star_fibre,hold,hnew,Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst u
    exact ⟨rfl,hsurvive⟩

/-- A live deposit reset replaces exactly its deleted old head by the
first actual new prefix type. -/
theorem deposit_reset_fibre (a : Params) (r : Fin 4) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  have hold := Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r a.1 a.2.1
      a.2.2.val (key_live a)
  change Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
    (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} at hold
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  have hdel := Tile.Construction.Passes.Delay.DepositOldBoundary.deposit_head_deleted r a.1 a.2.1
      a.2.2.val ph b f z hk
  have he : {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} \ E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact hn hdel
  rw [star_fibre,hold,N_reset_fibre,he,Finset.empty_union]

theorem idle_reset_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r μ p s
      (by simp [hk,DKey.live])
  · exact Tile.Construction.Passes.Delay.DepositFBoundary.idle_head_survives r μ p s ph hk
  · rw [hk]
    exact N_idle_reset_empty r μ p ph

theorem dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [star_fibre,Tile.Construction.Passes.Delay.DepositOldBoundary.U5_dormant_reset_empty,
      N_dormant_reset_empty]
  simp

end Tile.Construction.Passes.Delay.DepositRepairFibres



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

/-- The retained control after concatenation is the suffix run from the
retained prefix control, for the original bit-level source recursion. -/
theorem bitRun_state_append {State : Type} (delta : State → Bool → Bool × State)
    (s : State) (xs ys : List Bool) :
    (bitRun delta s (xs ++ ys)).2 = (bitRun delta (bitRun delta s xs).2 ys).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (delta s b).2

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

/-- Every original engine advances its retained prefix control by its
literal next transition. -/
theorem engine_stateAt_next (m : Engine) (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    Engine.stateAt m bits (c+1)=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
  rw [List.take_succ_eq_append_getElem hc,Travel.bitRun_state_append]
  rfl

/-- The exact DELAY station begins with its reader LU. -/
theorem delay_station_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Delay.Reader.readerTile
          mode p s b .lu) := rfl

/-- The exact DELAY station ends at its full fork tile. -/
theorem delay_station_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile mode p
          s b) := by
  simp only [Tile.Construction.Passes.Delay.Station.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- The actual retained final state is the transition at the actual last
column, for any original engine. -/
theorem engine_finalState_last (m : Engine) (bits : List Bool) (c : Nat)
    (hc : c < bits.length) (hlast : c+1=bits.length) :
    Engine.finalState m bits=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  have he := congrArg (fun k => Engine.stateAt m bits k) hlast
  have hf : Engine.stateAt m bits bits.length=Engine.finalState m bits := by
    simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,
        List.take_length]
    rfl
  exact (he.trans hf).symm.trans (engine_stateAt_next m bits c hc)

/-- The first actual finite-range index, without unfolding its payload. -/
theorem finRange_head {n : Nat} (hn : 0 < n) :
    (List.finRange n).head?=some (⟨0,hn⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ]
    simp only [List.head?_cons,Option.some.injEq]
    exact Fin.ext (by simp)

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

/-- The actual deposit source starts at its original first fresh tile. -/
theorem delayNew_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
    (placed f ((SourcePiece.delayNew run h).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length
        (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
              (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
            (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)))),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn
            (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex a)) := by
  dsimp only
  have hn : 0 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run h)
    simp only [hr,List.length_cons]
    omega
  simp only [placed,SourcePiece.moves,List.head?_map]
  rw [finRange_head hn]
  rfl

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

/-- A live source return begins with its exact first complete prefix tile. -/
theorem delay_prefix_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (k : Tile.Construction.Passes.Delay.Control.DKey)
    (hlive : k.live=true) (x y : ℤ) :
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mode p k x y).head?=
      some (Tile.Checker.TreeStock.pos x (y+2) 0,
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)) := by
  have hp := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos x y k hlive
  have hpoint : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x y k)
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)=(x,y+2,0) :=
    Tile.Construction.Passes.Delay.StructuralRouteEntry.getElem_zero_of_head _ _
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_head x y k hlive) hp
  simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.head?_map]
  rw [finRange_head hp]
  change some (Tile.Checker.TreeStock.pos
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.2,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive))=_
  rw [hpoint]

/-- The idle return starts at its actual complete reset-prefix tile. -/
theorem delayIdle_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (phase : Nat)
    (hk : run.key=.idle phase) (f : NativeFrame) :
    let x : ℤ := -1+32*(run.word.bits.length:ℤ)
    (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)).head?=
      some
          (f.place (Tile.Checker.TreeStock.pos x 2 0),
          Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
            (.idle phase) x 0
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x 0 (.idle phase)
              rfl))) := by
  dsimp only
  have hr := delay_prefix_head run.mode run.parity (.idle phase) rfl
    (-1+32*(run.word.bits.length:ℤ)) 0
  simp only [SourcePiece.moves,placed,List.head?_map,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,List.head?_append,
        zero_sub,zero_add,
    hr,Option.some_or,Option.map_some]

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

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem not_pending {before after : Occurrence} (h : NotOutStation after.source) :
    ¬ PendingRefinement before after := by
  intro pending
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [PendingRefinement, ha, hb] at pending

theorem not_fan_join {before : Dispatch.Occurrence} {after : Occurrence}
    (h : NotOutStation after.source) : ¬ Dispatch.OutgoingJoin before after := by
  intro joined
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [Dispatch.OutgoingJoin, ha, hb] at joined

/-- **Same-piece ancestry.** Every earlier source index of the piece of an actual registered
non-OUT-station occurrence is an actual earlier-or-equal registration of the same piece and
frame. -/
theorem piece_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r → NotOutStation r.source →
      ∀ (k : Nat), k ≤ r.index.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = r.source ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered hnot k hk
    by_cases same : k = r.index.val
    · exact ⟨p, le_rfl, r, registered, rfl, rfl, same.symm⟩
    have positive : 0 < r.index.val := by omega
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
        exact (not_fan_join hnot successor.graph).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨-, -, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent (hs ▸ hnot) k (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans hs, wf.trans hf, wi⟩
        · exact (not_pending hnot refine).elim
        · omega
        · omega

/-- **Join ancestry.** An actual registered index-zero non-entry occurrence of a
non-OUT-station piece was entered by a source join from an actual earlier completed piece in the
same frame. -/
theorem join_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source) (zero : r.index.val = 0)
    (notEntry : ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      PieceJoin b.source r.source ∧ b.frame = r.frame ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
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
      exact (not_fan_join hnot successor.graph).elim
    | outgoing previous _ successor =>
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · exact ⟨parent, earlier, previous, hparent, join, frame, last⟩
      · exact (notEntry (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor target last first)).elim

/-- The framed position of a registered writer is its literal indexed source move. -/
theorem writer_position (w : Occurrence) (piece : SourcePiece) (frame : NativeFrame)
    (index : Fin (piece.moves frame.turn).length)
    (hs : w.source = piece) (hf : w.frame = frame) (hi : w.index.val = index.val) :
    w.position = frame.place ((piece.moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  subst hs hf
  simp only [hi, List.get_eq_getElem]

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Out.OutgoingStationChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Station chain.** -/
theorem station_chain_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    {L : Nat} (S : StationFamily code hcode hseed L) :
    ∀ (n : Nat) (c : Fin L), c.val = n →
      ∀ (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence), (T.1 p hp).source = .outgoing r → r.source = S.st c →
      ∀ (c' : Fin L) (k : Nat),
        (c'.val < c.val ∧ k < ((S.st c').moves r.frame.turn).length) ∨
          (c' = c ∧ k ≤ r.index.val) →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = S.st c' ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc p hp r registered piece c' k bound
    rcases bound with ⟨less, hk⟩ | ⟨rfl, hk⟩
    · obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut c) 0 (Nat.zero_le _)
      have pos : 0 < c.val := by omega
      obtain ⟨a1, ha1, b, h1, join, f1, last⟩ :=
        join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ piece ▸ S.notOut c) i0
          (S.notEntry c r0 (s0.trans piece) pos)
      obtain ⟨c'', hc'', hb⟩ := S.join c b.source (by rw [← piece, ← s0]; exact join) pos
      have bound : (c'.val < c''.val ∧ k < ((S.st c').moves b.frame.turn).length) ∨
          (c' = c'' ∧ k ≤ b.index.val) := by
        by_cases lt : c'.val < c''.val
        · exact Or.inl ⟨lt, by rw [f1, f0]; exact hk⟩
        · have eq : c' = c'' := Fin.ext (by omega)
          subst eq
          refine Or.inr ⟨rfl, ?_⟩
          have hl : (b.source.moves b.frame.turn).length = ((S.st c').moves
              r.frame.turn).length := by
            rw [hb, f1, f0]
          omega
      obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        ih c''.val (by omega) c'' rfl a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b h1 hb
          c' k bound
      exact ⟨a, le_trans ha (le_trans (le_of_lt ha1) ha0), w, hw, ws, wf.trans (f1.trans f0), wi⟩
    · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        piece_index_writer T _ p hp rfl r registered (piece ▸ S.notOut _) k hk
      exact ⟨a, ha, w, hw, ws.trans piece, wf, wi⟩

end Tile.Construction.Passes.Out.OutgoingStationChain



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

theorem prior_mem_Blk (before : Occurrence) (q : Position 3)
    (member : q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
      fun m => before.frame.place m.1) :
    q ∈ (AuthSource.outgoing before : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ member)

theorem choiceStep_of_eq (a b : Occurrence) (same : b.choice = a.choice) : ChoiceStep a b := by
  unfold ChoiceStep
  rw [← same]
  rcases b.choice with _ | r <;> simp

end

end Tile.Construction.Passes.Out.ReturnRegistration



end

-- source: Tile.Construction.Passes.Delay.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Select.SeamLifts

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem close_mode (s t : String) : s++"]~"++t=(s++"]")++"~"++t :=
  congrArg (fun a=>a++t) (show s++"]"++"~"=s++("]"++"~") from String.append_assoc).symm

theorem mode_parts (g : Label) (wire : StationWire g) :
    ∃stem mu,Tile.Construction.Passes.Delay.Spelling.spell
        g=stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | north mu port => exact ⟨_,mu,rfl⟩
  | guide mu p state port =>
    cases port with
    | entrance => exact ⟨_,mu,close_mode
        ("c43-r1-guide-in["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
    | edge i => exact ⟨_,mu,close_mode
        ("c43-r1-edge[guide,"++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state++","++toString i.val) _⟩
    | fork => exact ⟨_,mu,close_mode
        ("c43-r1-guide-fork["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
  | _ => cases wire

theorem has_tilde (g : Label) (wire : StationWire g) :
    '~'∈(Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  obtain ⟨stem,mu,eq⟩:=mode_parts g wire
  rw [eq]
  simp only [String.toList_append,List.mem_append]
  exact Or.inl (Or.inr (by decide))

attribute [local irreducible] Tile.Construction.Family.OwnedCore.HeadIn

theorem query_first (g : Label) (wire : StationWire g) :
    (Tile.Construction.Passes.Delay.Spelling.spell g).toList[0]?=some 'c' := by
  cases g with
  | north mu port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.spell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | guide mu p s port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    all_goals decide
  | _ => cases wire

theorem nonC_apart (s : String) (c : Char) (hc : c≠'c')
    (hs : s.toList[0]?=some c) : Away s := by
  apply apart_of_char s 0 c _ hs
  exact fun g wire=>⟨'c',Ne.symm hc,query_first g wire⟩

theorem apart_of_stock {F : Tile.Construction.Family.Family String}
    (hF : ∀t∈F.stock,TileAway t) : F.FaceLabelsIn (fun _ l=>Away l) :=
  fun i e l h=>hF _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l h

theorem z10_seed_apart : Tile.Construction.FrameZero.Seed.family.FaceLabelsIn
    (fun _ l=>Away l) := by
  have leg (l : Tile.Construction.Labels.LegSource.Label) :
      Away (Tile.Construction.Labels.LegSource.spell l) := by
    cases l <;> (try (rename_i b; cases b)) <;>
      apply apart_namespace _ 'd' (by decide) (by decide) (by decide) <;>
      simp [Tile.Construction.Labels.LegSource.spell,String.toList_append]
  have root : Away Tile.Construction.FrameZero.Seed.privateRootGlue := by
    apply nonC_apart _ 'D' (by decide)
    dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
    apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  apply apart_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e=some l) : Away l := by
    obtain ⟨m,rfl⟩:=Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩:=(Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩:=hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- The original RouteOK cut at a symbolic ordinal. This only exposes the
existing source certificate; it creates no new path or occupancy premise. -/
theorem route_step_at {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (i : Nat) :
    ∀ (A : Finset (Position 3)) (xs : List (PhysicalMove 3 L)),
      RouteOK S index A xs → ∀hi : i+1<xs.length,
      ∃d,LocalStepOK S index (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
          (xs.take i))
        ⟨xs[i]'(by omega),d,xs[i+1]'hi⟩ := by
  induction i with
  | zero =>
    intro A xs route bound
    cases xs with
    | nil => simp at bound
    | cons a xs =>
      cases xs with
      | nil => simp at bound
      | cons b rest =>
          simpa only [List.take_zero,Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
              List.foldl_nil,Nat.zero_add,List.getElem_cons_succ,List.getElem_cons_zero] using
              route.1
  | succ i ih =>
    intro A xs route bound
    cases xs with
    | nil => simp at bound
    | cons a xs =>
      cases xs with
      | nil => simp at bound
      | cons b rest =>
        have hbound : i+1<(b::rest).length := by simp only [List.length_cons] at bound ⊢;omega
        obtain ⟨d,step⟩:=ih (insert a.1 A) (b::rest) route.2 hbound
        refine ⟨d,?_⟩
        simpa only [List.take_succ_cons,Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
            List.foldl_cons,
          List.getElem_cons_succ] using step

theorem station_route (run : DelayRun) (column : Fin run.word.bits.length) :
    RouteOK Tile.Construction.Passes.Delay.Stage.J.refDly
        (canonicalIndex Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet)
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial run.mode run.parity
          (stationState run column)
        (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length)))
      (stationNative run column) := by
  have h:=Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
    Tile.Construction.Passes.Delay.Stage.J.refDly
        Tile.Construction.Passes.Delay.Stage.J.refDly_tileSet
        Tile.Construction.Passes.Delay.Stage.J.refDly_pos
    run.mode run.parity (stationState run column) (run.word.bits[column.val]'column.isLt)
    (decide (column.val+1=run.word.bits.length))
  rw [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template] at h
  exact h

theorem station_move (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val)
        ((stationNative run column)[(stationIndex run column r source).val]).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        ((stationNative run column)[(stationIndex run column r source).val]).2) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map,stationNative,stationState,stationIndex]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem station_strip_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (Tile.Construction.Passes.Delay.Driver.readGuard (run.word.bits[column.val]'column.isLt)))∈
        (AuthSource.outgoing r : AuthSource code hcode hseed).Blk ∧
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
          (column.val+1=run.word.bits.length))))∈
        (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  constructor
  all_goals
    unfold AuthSource.Blk
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
        some (.outgoing ⟨run.word,.delay run⟩ r.frame) := by
      simp only [stage,source,SourcePiece.context]
    rw [hs]
    change _∈(needs hcode hseed (.outgoing ⟨run.word,.delay run⟩ r.frame)).map Need.position
    unfold needs
  · apply List.mem_map.mpr
    refine ⟨⟨.read column.val (run.word.bits.get column),_⟩,?_,rfl⟩
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨column,List.mem_finRange column,?_⟩
    exact List.mem_cons_self
  · apply List.mem_map.mpr
    refine ⟨⟨.exit column.val (decide (column.val+1=run.word.bits.length)),_⟩,?_,rfl⟩
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨column,List.mem_finRange column,?_⟩
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem station_prefix_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column)
    (q : Position 3) (member : q∈((stationNative run column).take r.index.val).map Prod.fst) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) q)∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Passes.Out.ReturnRegistration.prior_mem_Blk
  simp only [source]
  change _∈(((stationNative run column).map (fun m=>(Position.translate
    (columnOrigin run.word.bits.length column.val) m.1,
        delayTile r.frame.turn m.2))).take r.index.val).map _
  rw [←List.map_take,List.map_map]
  obtain ⟨m,hm,hq⟩:=List.mem_map.mp member
  exact List.mem_map.mpr ⟨m,hm,congrArg (fun q=>r.frame.place
      (Position.translate (columnOrigin run.word.bits.length column.val) q)) hq⟩

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

theorem earlier_station_writer (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (earlier : Fin run.word.bits.length) (less : earlier.val<column.val)
    (index : Fin ((SourcePiece.delayStation run earlier).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b≤history.rank a) (w : Occurrence),
      (T.1 b (lt_of_le_of_lt hb ha)).source=.outgoing w ∧
      w.source=.delayStation run earlier ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  exact station_chain_writer T
    (Tile.Construction.Passes.Delay.StripWriters.delayFamily (code:=code) (hcode:=hcode)
        (hseed:=hseed) run)
    column.val column rfl a ha r registered source earlier index.val (Or.inl ⟨less,index.isLt⟩)

theorem earlier_station_last (run : DelayRun) (column : Fin run.word.bits.length)
    (j : Fin 4) :
    ∃i : Fin ((SourcePiece.delayStation run column).moves j).length,
      (((SourcePiece.delayStation run column).moves j).get i).1=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0) := by
  have last:=Tile.Construction.Arm.Parents.delay_station_last run.mode run.parity
    (stationState run column) (run.word.bits[column.val]'column.isLt)
  have head:=Tile.Construction.Arm.Parents.delay_station_head run.mode run.parity
    (stationState run column) (run.word.bits[column.val]'column.isLt)
  change (stationNative run column).head?=some _ at head
  have nonempty : stationNative run column≠[]:=by intro empty; rw [empty] at head; cases head
  have positive:=List.length_pos_of_ne_nil nonempty
  let i : Fin ((SourcePiece.delayStation run column).moves j).length :=
    ⟨(stationNative run column).length-1,by simpa only [SourcePiece.moves,List.length_map] using
                                                (show
        (stationNative run column).length-1<(stationNative run column).length by omega)⟩
  refine ⟨i,?_⟩
  have eq : (stationNative run column)[(stationNative run column).length-1]=
      (pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
        (stationState run column) (run.word.bits[column.val]'column.isLt)) := by
    rw [List.getLast?_eq_getElem?] at last
    simpa only [List.getElem?_eq_getElem (show (stationNative run column).length-1<(stationNative
        run column).length by omega),Option.some.injEq] using last
  simp only [SourcePiece.moves,List.get_eq_getElem,List.getElem_map,i]
  change (Position.translate (columnOrigin run.word.bits.length column.val)
    ((stationNative run column)[(stationNative run column).length-1]).1)=_
  rw [eq]

theorem changed_lo_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label)
    (member : x∈(if p==.odd then Tile.Construction.Passes.Delay.Return.oddLoTail mu p s b
      else Tile.Construction.Passes.Delay.Return.evenLoTail mu p s b)) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire
      (Tile.Construction.Passes.Delay.Station.changedLoTile mu p s b x.1 x.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even==Parity.odd)=false from rfl,Bool.false_eq_true,ite_false,
      Tile.Construction.Passes.Delay.Return.evenLoTail,List.mem_cons,List.not_mem_nil,
          or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      intro e g exit face
      rcases e with ⟨axis,sign⟩
      fin_cases axis <;> cases sign <;>
        simp [Tile.Construction.Passes.Delay.Station.changedLoTile,
            Tile.Construction.Passes.Delay.Store.tile2,
          xm,xp,ym,yp,zm,zp,pos] at face
      all_goals subst g; simp [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire] at exit
  | odd =>
    simp only [show (Parity.odd==Parity.odd)=true from rfl,ite_true,
      Tile.Construction.Passes.Delay.Return.oddLoTail,List.mem_singleton] at member
    subst x
    intro e g exit face
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.Passes.Delay.Station.changedLoTile,
          Tile.Construction.Passes.Delay.Store.tile2,
        xm,xp,ym,yp,zm,zp,pos] at face
    all_goals subst g; simp [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire] at exit

theorem return_piece_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label) (member : x∈Tile.Construction.Passes.Delay.Station.nativeReturnPiece
        mu p s b) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire x.2 := by
  simp only [Tile.Construction.Passes.Delay.Station.nativeReturnPiece,List.mem_append] at member
  rcases member with path | tail
  · exact Tile.Construction.Passes.Delay.ExitReceivers.noExitWire_nativeReturnPath mu p s b x path
  · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp tail
    exact changed_lo_no_exit mu p s b m hm

theorem reader_exit_face (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (role : Tile.Construction.Passes.Delay.Reader.Role) (e : Direction 3) (g : Label)
    (exit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g=true)
    (face : Tile.Construction.Passes.Delay.Reader.readerTile mu p s b role e=some g) :
    role=.lu ∧ e=zm := by
  cases role <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at face
  all_goals
      split_ifs
          at face <;> cases
                          face <;> simp_all
                                      [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire]

theorem guide_no_exit (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire
        (Tile.Construction.Passes.Delay.Guide.guideTile mu p s i) := by
  intro e g exit face
  simp only [Tile.Construction.Passes.Delay.Guide.guideTile] at face
  split_ifs at face <;> cases face <;> simp_all
                                          [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire]

/-- Before the actual fork, the only exit-wire face is the first reader's
assigned input. In particular no hidden reset or LO3 output is discarded. -/
theorem station_prefix_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (member : m∈Tile.Construction.Passes.Delay.Station.nativeStationPiece mu p s b++
      Tile.Construction.Passes.Delay.Guide.guidePiece mu p (delta s b).2)
    (e : Direction 3) (g : Label) (exit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire
        g=true)
    (face : m.2 e=some g) : m.1=pos (-1) 1 1 ∧ e=zm := by
  simp only [Tile.Construction.Passes.Delay.Station.nativeStationPiece,List.mem_append] at member
  rcases member with ((reader | store) | ret) | guide
  · obtain ⟨role,_,eq⟩:=List.mem_map.mp reader
    have tile : Tile.Construction.Passes.Delay.Reader.readerTile mu p s b role=m.2:=congrArg
        Prod.snd eq
    obtain ⟨rfl,he⟩:=reader_exit_face mu p s b role e g exit ((congrFun tile e).trans face)
    exact ⟨(congrArg Prod.fst eq).symm,he⟩
  · exact False.elim (Tile.Construction.Passes.Delay.ExitReceivers.noExitWire_nativeStorePiece mu p
      s b m store e g exit face)
  · exact False.elim (return_piece_no_exit mu p s b m ret e g exit face)
  · obtain ⟨i,_,eq⟩:=List.mem_map.mp guide
    have tile : Tile.Construction.Passes.Delay.Guide.guideTile mu p (delta s b).2 i=m.2:=congrArg
        Prod.snd eq
    exact False.elim (guide_no_exit mu p (delta s b).2 i e g exit ((congrFun tile e).trans face))

theorem station_choice_none (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) : r.choice=none := by
  have h:=r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source];rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h;cases h

theorem station_serial_target (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) (ref : EntryRef)
    (more : r.index.val+1<(stationNative run column).length) :
    ∃after : Occurrence,SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.index.val=r.index.val+1 ∧ after.source=r.source := by
  have bound : r.index.val+1<(r.source.moves r.frame.turn).length := by
    simpa only [source,SourcePiece.moves,List.length_map] using more
  let after : Occurrence:=⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · exact Tile.Construction.Passes.Out.ReturnRegistration.choiceStep_of_eq r after
      (by change none=r.choice;rw [station_choice_none run column r source])
  · change (if h : r.index.val+1=0 then _ else _)=_
    rw [dif_neg (by omega)]
    rfl

theorem station_nonexit_wire (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (member : m∈Tile.Construction.Passes.Delay.Station.stationPiece mu p
        s b)
    (e : Direction 3) (g : Label) (face : m.2 e=some g)
    (notExit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g≠true) :
    StationWire g ∧ NotLaunch g := by
  have forbid:=Tile.Construction.Passes.Delay.StationExclusion.noForbidden_stationPiece mu p s b m
      member
  have wire : StationWire g := by
    cases g with
    | north mu port | guide mu p state port => trivial
    | resetStart mu p key => exact False.elim (notExit rfl)
    | west w => exact False.elim (forbid e (.west w) face)
    | route mu p k port => exact False.elim (forbid e (.route mu p k port) face)
    | gate mu p => exact False.elim (forbid e (.gate mu p) face)
    | excursion mu p k port => exact False.elim (forbid e (.excursion mu p k port) face)
  refine ⟨wire,?_⟩
  intro nu q state equal
  apply notExit
  rw [equal]
  rfl

theorem frame_place_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d:=(Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply frame_place_injective r.frame
    rw [←Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd

theorem station_strip_parent_mem_Blk (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) :
    r.frame.place (pos (-1) 1 0)∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [hs]
  change _∈(needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  refine List.mem_map.mpr ⟨⟨.parent,r.frame.place (pos (-1) 1 0)⟩,?_,rfl⟩
  simp [strip]

theorem station_producer_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (position : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (pos (-1) 1 0))=(history.placement c).position) : False := by
  by_cases zero : column.val=0
  · have origin:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq column.isLt
    have place : Position.translate (columnOrigin run.word.bits.length column.val) (pos (-1) 1 0)=
        pos (-1) 1 0 := by
      rw [origin,zero]
      funext axis
      fin_cases axis <;> simp [Position.translate_apply,pos]
    rw [place] at position
    exact fresh (position ▸ station_strip_parent_mem_Blk run column r source)
  · let previous : Fin run.word.bits.length:=⟨column.val-1,by omega⟩
    have less : previous.val<column.val := by dsimp [previous];omega
    obtain ⟨index,hi⟩:=earlier_station_last run previous r.frame.turn
    obtain ⟨b,hb,w,hw,ws,wf,wi⟩:=earlier_station_writer T a ha r registered run column source
        previous less index
    have writer:=writer_position w (.delayStation run previous) r.frame index ws wf wi
    rw [hi] at writer
    have same : Position.translate (columnOrigin run.word.bits.length previous.val) (pos 31 1 0)=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos (-1) 1 0) := by
      rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq previous.isLt,
          Tile.Construction.Passes.Fup.Links.columnOrigin_eq column.isLt]
      have values : (column.val : Int)=(previous.val : Int)+1 := by dsimp [previous];omega
      funext axis
      fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
    rw [same] at writer
    have node:=(T.1 b (lt_of_le_of_lt hb ha)).node_eq
    rw [hw] at node
    have earlier : (history.placement b).position=w.position:=(congrArg Prod.fst node).symm
    exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
      (earlier.trans (writer.trans position))

theorem station_occupied_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (member : q∈Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial run.mode run.parity
          (stationState run column)
        (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length)))
      ((stationNative run column).take r.index.val))
    (position : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) q)=
      (history.placement c).position) : False := by
  rw [Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter] at member
  rcases member with initial | earlier
  · simp only [Tile.Construction.Passes.Delay.StationRoute.stationInitial,
      Tile.Construction.Passes.Delay.Driver.driver,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at initial
    rcases initial with (read | exit) | producer
    · subst q
      exact fresh (position ▸ (station_strip_mem_Blk run column r source).1)
    · subst q
      exact fresh (position ▸ (station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run
          column r source).2)
    · subst q
      exact station_producer_not_birth T c hc a ha r registered run column source fresh position
  · exact fresh (position ▸ station_prefix_mem_Blk run column r source q earlier)

theorem translated_nbr (v q : Position 3) (d : Direction 3) :
    nbr (Position.translate v q) d=Position.translate v (nbr q d) := by
  funext axis
  simp only [nbr,Position.translate_apply]
  omega

theorem native_incoming (parent child : PhysicalTile 3 Label) (d : Direction 3) (g : Label)
    (owned : child∈Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (sender : parent d=some g) (receiver : child d.opposite=some g) :
    child∈incomingTiles Tile.Construction.Passes.Delay.Stage.J.refDly parent d := by
  apply mem_incomingTiles.mpr
  refine ⟨owned,?_⟩
  change 0<Tile.Construction.Passes.Delay.Stage.J.unitGlue.bond (child d.opposite) (parent d)
  rw [receiver,sender,GluePhysics.bond_same]
  exact Nat.one_pos

theorem raw_station_internal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (more : r.index.val+1<(stationNative run column).length) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a<N:=hc ▸ ha
  have reg : (T.1 a haN).source=.outgoing r:=registered
  let m : PhysicalMove 3 Label:=(stationNative run column)[r.index.val]'(by omega)
  let next : PhysicalMove 3 Label:=(stationNative run column)[r.index.val+1]'more
  let A:=Tile.Construction.Passes.Delay.StationRoute.stationInitial run.mode run.parity
      (stationState run column)
    (run.word.bits[column.val]'column.isLt) (decide (column.val+1=run.word.bits.length))
  let B:=Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A
      ((stationNative run column).take r.index.val)
  obtain ⟨out,step⟩:=route_step_at Tile.Construction.Passes.Delay.Stage.J.refDly
    (canonicalIndex Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet) r.index.val A
    (stationNative run column) (station_route run column) more
  change LocalStepOK Tile.Construction.Passes.Delay.Stage.J.refDly
      (canonicalIndex Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet)
    B ⟨m,out,next⟩ at step
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=station_move run column r source
  change r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val) m.1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) at move
  have world : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (nbr m.1 d))=(history.placement c).position := by
    rw [←translated_nbr,←Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
        m.1))
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
    rw [←he,position,Occurrence.position,move]
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,he,
      Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,spelled⟩:=Option.map_eq_some_iff.mp face
  have notExit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g≠true := by
    intro exit
    let pre:=Tile.Construction.Passes.Delay.Station.nativeStationPiece run.mode run.parity
        (stationState run column)
      (run.word.bits[column.val]'column.isLt)++
      Tile.Construction.Passes.Delay.Guide.guidePiece run.mode run.parity
          (delta (stationState run column)
        (run.word.bits[column.val]'column.isLt)).2
    have length : (stationNative run column).length=pre.length+1 := by
      simp only [stationNative,Tile.Construction.Passes.Delay.Station.stationPiece,pre,
          List.length_append,List.length_singleton]
    have bound : r.index.val<pre.length:=by omega
    have member : m∈pre := by
      dsimp only [m]
      have shape : stationNative run column=pre++[(pos 31 1 0,
          Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
              (stationState run column)
            (run.word.bits[column.val]'column.isLt))] := rfl
      simpa only [shape,List.getElem_append_left bound] using
        (List.getElem_mem bound : pre[r.index.val]∈pre)
    obtain ⟨atFirst,back⟩:=station_prefix_exit run.mode run.parity (stationState run column)
      (run.word.bits[column.val]'column.isLt) m member d g exit nativeFace
    have producer : nbr m.1 d=pos (-1) 1 0 :=
      (congrArg₂ nbr atFirst back).trans (by decide +kernel)
    rw [producer] at world
    exact station_producer_not_birth T c hc a haN r reg run column source fresh world
  have member : m∈stationNative run column:=List.getElem_mem (by omega)
  obtain ⟨wire,launch⟩:=station_nonexit_wire run.mode run.parity (stationState run column)
    (run.word.bits[column.val]'column.isLt) m member d g nativeFace notExit
  have opposite : (Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      d.opposite=e.opposite := by
    rw [he]
    exact Tile.Construction.Family.OwnedFrame.turnJ_opp _ _
  have actualFibre :
      (history.placement
      c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d.opposite)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
          r.frame.turn)) := by
    rw [opposite,spelled]
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
  obtain ⟨u,hu,rendered⟩:=(star_station_fibre g wire launch r.frame.turn d.opposite _).mp
      actualFibre
  obtain ⟨nativeStock,nativeRecv⟩:=Tile.Construction.Family.Family.mem_fibre.mp hu
  have incoming:=native_incoming m.2 u d g nativeStock nativeFace nativeRecv
  have selected : d=out := by
    by_contra different
    rcases step.2.2.2 d different with blocked | empty
    · exact station_occupied_not_birth T c hc a haN r reg run column source fresh _ blocked world
    · rw [←indexedIncoming_eq_incomingTiles Tile.Construction.Passes.Delay.Stage.J.refDly
        (canonicalIndex Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet)
        (canonicalIndex_checkB Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet),
            empty] at incoming
      exact Finset.notMem_empty _ incoming
  have nextTile : u=next.2 := by
    rw [selected,←indexedIncoming_eq_incomingTiles Tile.Construction.Passes.Delay.Stage.J.refDly
      (canonicalIndex Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet)
      (canonicalIndex_checkB Tile.Construction.Passes.Delay.Stage.J.refDly.tileSet),
          step.2.2.1] at incoming
    exact Finset.mem_singleton.mp incoming
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,same⟩:=
    station_serial_target run column r source (.birth (history.rank c)) more
  have afterMove:=station_move run column after (same.trans source)
  have data : after.localMove=(Position.translate (columnOrigin run.word.bits.length column.val)
      next.1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2) := by
    simpa only [stationIndex,index,frame] using afterMove
  have edge : nbr r.position e=after.position := by
    change nbr (r.frame.place r.localMove.1) e=after.frame.place after.localMove.1
    rw [move,data,frame,he]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
        m.1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn d)=r.frame.place
          (Position.translate (columnOrigin run.word.bits.length column.val) next.1)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr,selected,step.1]
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have input : after.inputFace=e.opposite := input_of_neighbor after e.opposite
    (by rw [predecessor,←edge];exact nbr_nbr_opposite _ _)
  have child : (history.placement c).tile=after.tile := by
    change _=after.localMove.2
    rw [data,←nextTile]
    exact rendered.symm
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [input,←edge];exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [input,←child];exact recv
    · rw [input,Direction.opposite_opposite]
      change r.localMove.2 e=some label
      rw [move]
      simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,he,
          Equiv.symm_apply_apply,
        nativeFace,Option.map_some]
      exact congrArg some spelled

theorem station_final_move (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
            (stationState run column)
          (run.word.bits[column.val]'column.isLt))) := by
  have bound : r.index.val<(stationNative run column).length :=
      (stationIndex run column r source).isLt
  have length : r.index.val+1=(stationNative run column).length := by
    simpa only [source,SourcePiece.moves,List.length_map] using last
  have h:=Tile.Construction.Arm.Parents.delay_station_last run.mode run.parity
      (stationState run column)
    (run.word.bits[column.val]'column.isLt)
  rw [List.getLast?_eq_getElem?] at h
  have index : (stationNative run column).length-1=r.index.val:=by omega
  change (stationNative run column)[(stationNative run column).length-1]?=some _ at h
  rw [index,List.getElem?_eq_getElem bound] at h
  have move:=station_move run column r source
  simpa only [stationIndex,Option.some.inj h] using move

theorem station_fork_back_block (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val) (pos 30 1 0))∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply station_prefix_mem_Blk run column r source
  let pre:=Tile.Construction.Passes.Delay.Station.nativeStationPiece run.mode run.parity
      (stationState run column)
    (run.word.bits[column.val]'column.isLt)++
    Tile.Construction.Passes.Delay.Guide.guidePiece run.mode run.parity
        (delta (stationState run column)
      (run.word.bits[column.val]'column.isLt)).2
  have shape : stationNative run column=pre++[(pos 31 1 0,
      Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity (stationState run column)
        (run.word.bits[column.val]'column.isLt))] := rfl
  have length : r.index.val=pre.length := by
    have h : r.index.val+1=(stationNative run column).length := by
      simpa only [source,SourcePiece.moves,List.length_map] using last
    rw [shape,List.length_append,List.length_singleton] at h
    omega
  rw [shape,length,List.take_append,List.take_length,Nat.sub_self,List.take_zero,List.append_nil]
  apply List.mem_map.mpr
  refine ⟨(pos 30 1 0,Tile.Construction.Passes.Delay.Guide.guideTile run.mode run.parity
    (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 62),?_,rfl⟩
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(62 : Fin 63),List.mem_finRange _,?_⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62=(30,1,0):=by decide +kernel
  simp only [point]

theorem local_head_of_placed (f : NativeFrame) (xs : List StringMove) (m : StringMove)
    (head : (Tile.Construction.Intake.DeliveryMoves.placed f xs).head?=some (f.place m.1,m.2)) :
        xs.head?=some m := by
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.head?_map] at head
  cases h : xs.head? with
  | none => rw [h] at head;cases head
  | some x =>
    rw [h,Option.map_some,Option.some.injEq] at head
    injection head with hp ht
    exact congrArg some (Prod.ext (frame_place_injective f hp) ht)

theorem station_join_target (run : DelayRun) (column : Fin run.word.bits.length)
    (r : Occurrence) (source : r.source=.delayStation run column) (ref : EntryRef)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length)
    (piece : SourcePiece) (context : piece.context=r.source.context)
    (noChoice : piece.choiceReached 0=false)
    (join : PieceJoin r.source piece) (m : StringMove)
    (head : (piece.moves r.frame.turn).head?=some m)
    (producer : piece.producer=r.localMove.1) :
    ∃after : Occurrence,SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorPosition=r.position ∧
          after.localMove=m := by
  have positive : 0<(piece.moves r.frame.turn).length := by
    cases h : piece.moves r.frame.turn with
    | nil => rw [h] at head;cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,r.ref,piece,r.frame,by
      unfold SourcePiece.FrameCompatible;rw [context];exact r.frame_eq,
    by rw [context];exact r.nonemptyWord,⟨0,positive⟩,none,noChoice.symm⟩
  have data : after.localMove=m := by
    change (piece.moves r.frame.turn)[0]'positive=m
    rw [List.head?_eq_getElem?] at head
    exact Option.some.inj ((List.getElem?_eq_getElem positive).symm.trans head)
  refine ⟨after,SourceGraph.join r after join rfl last rfl ?_,rfl,rfl,rfl,rfl,?_,data⟩
  · unfold JoinChoice
    rw [source]
    cases piece <;> exact (station_choice_none run column r source).symm
  · change r.frame.place piece.producer=r.frame.place r.localMove.1
    rw [producer]

theorem station_join_finish (c : history.NonseedOccurrence) (r after : Occurrence)
    (graph : SourceGraph r after) (href : after.ref=.birth (history.rank c))
    (hpar : after.parent=r.ref) (hchoice : after.choice=none)
    (pred : after.predecessorPosition=r.position) (e : Direction 3)
    (position : (history.placement c).position=nbr r.position e)
    (edge : nbr r.position e=after.position)
    (label : String) (output : r.tile e=some label)
    (recv : (history.placement c).tile e.opposite=some label)
    (child : (history.placement c).tile=after.tile) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have input : after.inputFace=e.opposite:=input_of_neighbor after e.opposite
    (by rw [pred,←edge];exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,pred.symm,?_,?_⟩,href,hpar,hchoice,Prod.ext (position.trans edge) child⟩
  · rw [input,←edge];exact nbr_nbr_opposite _ _
  · refine ⟨label,?_,?_⟩
    · rw [input,←child];exact recv
    · rw [input,Direction.opposite_opposite];exact output

theorem column_step (run : DelayRun) (column next : Fin run.word.bits.length)
    (succ : next.val=column.val+1) :
    stationState run next=(delta (stationState run column)
        (run.word.bits[column.val]'column.isLt)).2 := by
  have h:=Tile.Construction.Arm.Parents.engine_stateAt_next (.delay run.initial) run.word.bits
      column.val column.isLt
  simpa only [stationState,succ,Engine.delta,Engine.State] using h

theorem column_final (run : DelayRun) (column : Fin run.word.bits.length)
    (final : column.val+1=run.word.bits.length) :
    run.finalState=(delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 :=
  Tile.Construction.Arm.Parents.engine_finalState_last (.delay run.initial) run.word.bits column.val
      column.isLt final

theorem column_origin_next (L : Nat) (c d : Fin L) (next : d.val=c.val+1) :
    Position.translate (columnOrigin L c.val) (pos 31 1 1)=
      Position.translate (columnOrigin L d.val) (pos (-1) 1 1) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt,
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq d.isLt]
  funext axis
  fin_cases axis <;> simp [Position.translate_apply,pos,next] <;> omega

theorem column_origin_last (L : Nat) (c : Fin L) (last : c.val+1=L) :
    columnOrigin L c.val=columnOrigin L (L-1) := by congr 1;omega

theorem idle_head_local (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (f : NativeFrame) (positive : 0<run.word.bits.length) :
    ((SourcePiece.delayIdle run phase key).moves f.turn).head?=some
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f.turn
          (Tile.Construction.Passes.Delay.Driver.headTile run.mode run.parity run.finalState)) := by
  have live : run.key.live=true:=by rw [key];rfl
  have hp:=Tile.Construction.Arm.Parents.delay_prefix_head run.mode run.parity run.key live 31 0
  have tile : Tile.Construction.Passes.Delay.Driver.headTile run.mode run.parity run.finalState=
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity run.key 31
          0
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 run.key live) := by
    unfold Tile.Construction.Passes.Delay.Driver.headTile
    change (((Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
        run.key 31 0).head?).map Prod.snd).getD _ = _
    rw [hp]
    rfl
  have h:=Tile.Construction.Arm.Parents.delayIdle_head run phase key f
  have origin : pos (-1+32*(run.word.bits.length : Int)) 2 0=
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 31 2 0) := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
  apply local_head_of_placed f
  rw [tile]
  -- The indexed prefix tile is translation invariant; the source head keeps its full tile.
  have shifted : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
      (.idle phase)
      (-1+32*(run.word.bits.length : Int)) 0
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex
          (-1+32*(run.word.bits.length : Int)) 0 (.idle phase) rfl)=
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity run.key 31
          0
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 run.key live) := by
    have shifted:=Tile.Construction.Passes.Delay.StructuralRouteTranslate.prefixTile_eq run.mode
        run.parity run.key
      (-1+32*(run.word.bits.length : Int))
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex
          (-1+32*(run.word.bits.length : Int)) 0 run.key live)
    have keys : (⟨.idle phase,rfl⟩ : {k : DKey // k.live=true})=⟨run.key,live⟩ :=
      Subtype.ext key.symm
    have same:=congrArg (fun k : {k : DKey // k.live=true}=>
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity k.val
        (-1+32*(run.word.bits.length : Int)) 0
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex
            (-1+32*(run.word.bits.length : Int)) 0 k.val k.property)) keys
    exact same.trans shifted
  dsimp only at h
  rw [origin,shifted] at h
  exact h

theorem new_head_local (run : DelayRun)
    (dep : ∃ph b first final,run.key=.deposit ph b first final) (f : NativeFrame) :
    ((SourcePiece.delayNew run dep).moves f.turn).head?=some
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 2 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile (depositParams run dep) f.turn
          (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex
              (depositParams run dep))) := by
  apply local_head_of_placed f
  have h:=Tile.Construction.Arm.Parents.delayNew_head run dep f
  have point : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run dep))
      (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex (depositParams run dep))=(31,
          2,0) := by
    obtain ⟨rest,eq⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start
        (depositParams run dep)
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
        Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex,eq,List.getElem_cons_zero]
  simpa only [point,Tile.Construction.Passes.Delay.StageGeometry.pointPosition] using h

theorem raw_station_final_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a<N:=hc ▸ ha
  have reg : (T.1 a haN).source=.outgoing r:=registered
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=station_final_move run column r source last
  have output : r.tile e=some label:=face
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,he,
      Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,spelled⟩:=Option.map_eq_some_iff.mp face
  have world : r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
      (nbr (pos 31 1 0) d))=(history.placement c).position := by
    rw [←translated_nbr,←Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
        (pos 31 1 0)))
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
    rw [←he,position,Occurrence.position,move]
  have branches : (d=xm ∧ g=.guide run.mode run.parity
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 .fork) ∨
      (d=zp ∧ g=.north run.mode (.lo run.parity
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 3)) ∨
      (d=yp ∧ g=.resetStart run.mode run.parity (resetToken
        (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2)) := by
    simp only [Tile.Construction.Passes.Delay.Station.forkTile] at nativeFace
    split_ifs at nativeFace with hx hz hy
    · exact Or.inl ⟨hx,(Option.some.inj nativeFace).symm⟩
    · exact Or.inr (Or.inl ⟨hz,(Option.some.inj nativeFace).symm⟩)
    · exact Or.inr (Or.inr ⟨hy,(Option.some.inj nativeFace).symm⟩)
  rcases branches with ⟨back,rfl⟩ | ⟨north,rfl⟩ | ⟨reset,rfl⟩
  · rw [back,show nbr (pos 31 1 0) xm=pos 30 1 0 by decide +kernel] at world
    exact False.elim (fresh (world ▸ station_fork_back_block T c hc a haN r reg run column source
        last))
  · by_cases final : column.val+1=run.word.bits.length
    · have blocked:=(station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run column r
        source).2
      simp only [final,decide_true,Tile.Construction.Passes.Delay.Driver.exitGuard,ite_true]
          at blocked
      rw [north,show nbr (pos 31 1 0) zp=pos 31 1 1 by decide +kernel] at world
      exact False.elim (fresh (world ▸ blocked))
    · let next : Fin run.word.bits.length:=⟨column.val+1,by have:=column.isLt;omega⟩
      have state:=column_step run column next rfl
      let piece : SourcePiece:=.delayStation run next
      let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length next.val)
          (pos (-1) 1 1),
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
          (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
              (stationState run next)
            (run.word.bits[next.val]'next.isLt) .lu))
      have head : (piece.moves r.frame.turn).head?=some m := by
        change Option.map (fun x : PhysicalMove 3 Label=>
          (Position.translate (columnOrigin run.word.bits.length next.val) x.1,
            delayTile r.frame.turn x.2)) (stationNative run next).head?=some m
        rw [Tile.Construction.Arm.Parents.delay_station_head]
        rfl
      have prod : piece.producer=r.localMove.1 := by
        rw [move]
        change Position.translate (columnOrigin run.word.bits.length next.val) (pos (-1) 1 0)=
          Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 1 0)
        rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq next.isLt,
            Tile.Construction.Passes.Fup.Links.columnOrigin_eq column.isLt]
        funext axis
        fin_cases axis <;> simp [Position.translate_apply,pos,next] <;> omega
      obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
        (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
        (by rw [source];exact PieceJoin.delayNext run column next rfl) m head prod
      have edge : nbr r.position e=after.position := by
        change nbr (r.frame.place r.localMove.1) e=after.frame.place after.localMove.1
        rw [move,data,frame,he,north]
        change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
            (pos 31 1 0)))
          (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zp)=r.frame.place m.1
        rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr,
          show nbr (pos 31 1 0) zp=pos 31 1 1 by
              decide +kernel,column_origin_next _ column next rfl]
      have child : (history.placement c).tile=after.tile := by
        have member:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
        rw [←spelled,he,north] at member
        simp only [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at member
        change
            (history.placement
            c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
              (.north run.mode (.lo run.parity
            (delta (stationState run column) (run.word.bits[column.val]'column.isLt)).2 3))
                r.frame.turn)) at member
        rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at member
        have eq:=Finset.mem_singleton.mp member
        change _=after.localMove.2
        rw [data]
        dsimp only [m]
        rw [state]
        exact eq
      exact station_join_finish c r after graph href hpar none pred e position edge label output
          recv child
  · by_cases final : column.val+1=run.word.bits.length
    · have state:=column_final run column final
      rw [←state] at spelled
      have prodColumn : columnOrigin run.word.bits.length column.val=
          columnOrigin run.word.bits.length (run.word.bits.length-1):=column_origin_last _ column
              final
      have producer : Position.translate (columnOrigin run.word.bits.length
          (run.word.bits.length-1))
          (pos 31 1 0)=r.localMove.1 := by rw [move,←prodColumn]
      have edgeAt : nbr r.position e=r.frame.place
          (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
              (pos 31 2 0)) := by
        change nbr (r.frame.place r.localMove.1) e=_
        rw [move,he,reset]
        change nbr (r.frame.place (Position.translate (columnOrigin run.word.bits.length column.val)
            (pos 31 1 0)))
          (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn yp)=_
        rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr,
          show nbr (pos 31 1 0) yp=pos 31 2 0 by decide +kernel,prodColumn]
      have member :
          (history.placement
          c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn ym)
          (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (.resetStart run.mode run.parity (resetToken run.finalState)) r.frame.turn)) := by
        rw [spelled,show ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
            ym)=e.opposite from by
          rw [he,reset];exact Tile.Construction.Family.OwnedFrame.turnJ_opp r.frame.turn yp]
        exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
      cases key : run.key with
      | dormant =>
        have token : resetToken run.finalState=.dormant run.finalState := by
          unfold resetToken
          change (match run.key with | .dormant=>ResetToken.dormant
                                          run.finalState | k=>ResetToken.live k)=_
          rw [key]
        rw [token] at member
        rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at member
        change
            (history.placement
            c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
              (.reset run.mode run.parity (.dormant run.finalState)) r.frame.turn)) at member
        rw [Tile.Construction.Passes.Delay.DepositRepairFibres.dormant_reset_empty] at member
        exact False.elim (Finset.notMem_empty _ member)
      | idle phase =>
        let piece : SourcePiece:=.delayIdle run phase key
        let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length
            (run.word.bits.length-1)) (pos 31 2 0),
          Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
            (Tile.Construction.Passes.Delay.Driver.headTile run.mode run.parity run.finalState))
        have head : (piece.moves r.frame.turn).head?=some m:=
          idle_head_local run phase key r.frame (by have:=column.isLt;omega)
        obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
          (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
          (by rw [source];exact PieceJoin.delayIdle run column final phase key) m head producer
        have live : run.key.live=true:=by rw [key];rfl
        rw [Tile.Construction.Passes.Delay.StructuralRouteEntry.resetToken_live _ live] at member
        rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at member
        change
            (history.placement
            c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
              (.reset run.mode run.parity (.live run.key)) r.frame.turn)) at member
        unfold DelayRun.key at member
        rw [Tile.Construction.Passes.Delay.DepositRepairFibres.idle_reset_fibre r.frame.turn
            run.mode run.parity run.finalState phase key] at member
        have child : (history.placement c).tile=after.tile := by
          change _=after.localMove.2
          rw [data]
          exact Finset.mem_singleton.mp member
        have edge : nbr r.position e=after.position := by
          change _=after.frame.place after.localMove.1
          rw [data,frame]
          exact edgeAt
        exact station_join_finish c r after graph href hpar none pred e position edge label output
            recv child
      | deposit ph bit first lastBit =>
        let dep : ∃ph b first final,run.key=.deposit ph b first final:=⟨ph,bit,first,lastBit,key⟩
        let piece : SourcePiece:=.delayNew run dep
        let m : StringMove:=(Position.translate (columnOrigin run.word.bits.length
            (run.word.bits.length-1)) (pos 31 2 0),
          Tile.Construction.Passes.Delay.DepositRepairStock.newTile (depositParams run dep)
              r.frame.turn
            (Tile.Construction.Passes.Delay.DepositRepairInternal.firstIndex
                (depositParams run dep)))
        have head : (piece.moves r.frame.turn).head?=some m:=new_head_local run dep r.frame
        obtain ⟨after,graph,href,hpar,none,frame,pred,data⟩:=station_join_target run column r source
          (.birth (history.rank c)) last piece (by rw [source];rfl) rfl
          (by rw [source];exact PieceJoin.delayNew run column final dep) m head producer
        have live : run.key.live=true:=by rw [key];rfl
        rw [Tile.Construction.Passes.Delay.StructuralRouteEntry.resetToken_live _ live] at member
        rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at member
        change
            (history.placement
            c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
              (.reset (depositParams run dep).1 (depositParams run dep).2.1
            (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key (depositParams run dep))))
                r.frame.turn)) at member
        rw [Tile.Construction.Passes.Delay.DepositRepairFibres.deposit_reset_fibre] at member
        have child : (history.placement c).tile=after.tile := by
          change _=after.localMove.2
          rw [data]
          exact Finset.mem_singleton.mp member
        have edge : nbr r.position e=after.position := by
          change _=after.frame.place after.localMove.1
          rw [data,frame]
          exact edgeAt
        exact station_join_finish c r after graph href hpar none pred e position edge label output
            recv child
    · have blocked:=(station_strip_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) run column r
        source).2
      simp only [final,decide_false,Tile.Construction.Passes.Delay.Driver.exitGuard,ite_false]
          at blocked
      rw [reset,show nbr (pos 31 1 0) yp=pos 31 2 0 by decide +kernel] at world
      exact False.elim (fresh (world ▸ blocked))

/-- Complete registration at every ordinal and column of the original
DELAY source station, including all actual final-fork continuations. -/
theorem raw_delay_station_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column) :
    ∃after : Occurrence,SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  by_cases more : r.index.val+1<(stationNative run column).length
  · exact raw_station_internal_node T c hc a ha parent r registered run column source more
  · have length : (r.source.moves r.frame.turn).length=(stationNative run column).length := by
      simp only [source,SourcePiece.moves,List.length_map,stationNative,stationState]
    have last : r.index.val+1=(r.source.moves r.frame.turn).length:=by have:=r.index.isLt;omega
    exact raw_station_final_node T c hc a ha parent r registered run column source last

/-- Original raw DELAY-station parent admission; every occupancy and full
receiver fact is produced from its source and strict earlier Tower. -/
theorem raw_delay_station_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_station_node T c hc a ha parent r registered run column source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered];exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

end

end Tile.Construction.Passes.Delay.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Select.SeamLifts in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (column : Fin run.word.bits.length)
    (source : r.source=.delayStation run column),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Delay.StationRegistration.raw_delay_station_admitted_proof
end
