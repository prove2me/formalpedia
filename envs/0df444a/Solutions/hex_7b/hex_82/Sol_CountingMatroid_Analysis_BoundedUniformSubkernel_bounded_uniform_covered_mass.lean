-- Prove2me | solution 1 for CountingMatroid.Analysis.BoundedUniformSubkernel.bounded_uniform_covered_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T16:22:24.125162+00:00
-- url     : https://prove2.me/submissions/e480b311-0df9-4eb4-aa03-634e40a8f307

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_71.hex_b7.Def_CountingMatroid_Analysis_BoundedUniformAbortMass
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_2c.hex_78.Def_CountingMatroid_Analysis_FiniteStoppedFiberMass
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Theorems.hex_df.hex_f2.Thm_CountingMatroid_Analysis_BoundedUniformSubkernel_bounded_uniform_total_mass
import Theorems.hex_30.hex_d2.Thm_CountingMatroid_Analysis_BoundedUniformSubkernel_bounded_uniform_value_symmetry

namespace CountingMatroid.Analysis.BoundedUniformSubkernel
end CountingMatroid.Analysis.BoundedUniformSubkernel
namespace CountingMatroid.Analysis.BoundedUniformSuccessWords
end CountingMatroid.Analysis.BoundedUniformSuccessWords
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.FiniteObservationMarkov
end CountingMatroid.Analysis.FiniteObservationMarkov
namespace CountingMatroid.Analysis.FiniteTapePrefixBound
end CountingMatroid.Analysis.FiniteTapePrefixBound
namespace CountingMatroid.Analysis.InitialRestartLaw
end CountingMatroid.Analysis.InitialRestartLaw
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Covered successful bounded draws are subuniform, including the zero-bit
singleton draw. The estimate sums all stopping cursors before composing a
fresh-suffix continuation. -/
namespace CountingMatroid.Analysis.BoundedUniformSubkernel
open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.FiniteStoppedFiberMass
open CountingMatroid.Analysis.BoundedUniformSuccessWords

/-- INTERNAL: Every event on a finite fair suffix has mass at most one. -/
theorem fair_mass_le_one (head : List Bool) (t : ℕ) (E : (ℕ → Bool) → Prop) :
    fairMass head t E ≤ 1 := by
  classical
  calc
    fairMass head t E ≤ ∑ _ : List.Vector Bool t, 1 / (2 : ℝ) ^ t := by
      apply Finset.sum_le_sum
      intro bits _
      split_ifs <;> first | exact le_rfl | positivity
    _ = 1 := by simp [card_vector]













end CountingMatroid.Analysis.BoundedUniformSubkernel

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! Covered successful bounded draws are subuniform, including the zero-bit
singleton draw. The estimate sums all stopping cursors before composing a
fresh-suffix continuation. -/
namespace CountingMatroid.Analysis.BoundedUniformSubkernel
end CountingMatroid.Analysis.BoundedUniformSubkernel
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.BoundedUniformSubkernel
open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.FiniteStoppedFiberMass
open CountingMatroid.Analysis.BoundedUniformSuccessWords

/-- INTERNAL: After summing all covered stopping endpoints, each successful
value has mass at most the corresponding exact uniform probability.
TEXLINE: main.tex:1392-1401 -/
theorem solution (head : List Bool)
    (trials v t value : ℕ) (hv : 0 < v) (ha : value < v) :
    fairMass head t (fun tape => ∃ stop, stop ≤ head.length + t ∧
      (boundedUniform tape trials v head.length).val = (some value, stop)) ≤
      1 / (v : ℝ) := by
  classical
  by_cases htwo : 2 ≤ v
  · have hsum := bounded_uniform_total_mass head trials v t
    have heq (a : Fin v) := bounded_uniform_value_symmetry head trials v t
      a.val value htwo a.isLt ha
    simp_rw [heq] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    apply (le_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < v)).mpr
    simpa only [mul_comm] using hsum
  · have hvone : v = 1 := by omega
    subst v
    simpa using fair_mass_le_one head t (fun tape => ∃ stop,
      stop ≤ head.length + t ∧
      (boundedUniform tape trials 1 head.length).val = (some value, stop))
