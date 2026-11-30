-- Prove2me | solution 1 for CountingMatroid.Analysis.ChainStepBitBound.chain_step_bit_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T15:37:29.103428+00:00
-- url     : https://prove2.me/submissions/ee88d0b7-97a0-4a85-896d-ca408229b556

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
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_9b.hex_73.Def_CountingMatroid_Analysis_ChainDrawSiteReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_17.hex_53.Def_CountingMatroid_Analysis_PhaseChainWork
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Theorems.hex_d7.hex_f1.Thm_CountingMatroid_Analysis_ChainStepBitBound_boundedUniform_cursor_le
import Theorems.hex_b8.hex_53.Thm_CountingMatroid_Analysis_PhaseChainWork_weightOfKind_work_size
import Theorems.hex_72.hex_0f.Thm_CountingMatroid_Analysis_ScheduleOtherStepsEnvelope_binaryRatLength_mul_le

namespace CountingMatroid.Analysis.ChainStepBitBound
end CountingMatroid.Analysis.ChainStepBitBound
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
section


set_option autoImplicit false

namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope

open CountingMatroid.Model
open CountingMatroid.Model.Subroutines















/-- INTERNAL: Rational inversion swaps numerator and denominator lengths. -/
theorem binaryRatLength_inv_eq (q : ℚ) :
    binaryRatLength q⁻¹ = binaryRatLength q := by
  by_cases hz : q.num = 0
  · have hq : q = 0 := Rat.zero_of_num_zero hz
    simp [hq]
  · unfold binaryRatLength binaryNatLength
    simp [Rat.num_inv, Rat.den_inv, Int.natAbs_mul,
      Int.natAbs_sign, hz, Int.natAbs_natCast]
    omega

/-- INTERNAL: Rational division adds no more binary encoding length than
multiplication by the denominator's reciprocal. -/
theorem binaryRatLength_div_le (q s : ℚ) :
    binaryRatLength (q / s) ≤ binaryRatLength q + binaryRatLength s := by
  rw [div_eq_mul_inv]
  simpa only [binaryRatLength_inv_eq] using binaryRatLength_mul_le q s⁻¹















end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope

end

section


set_option autoImplicit false

namespace CountingMatroid.Analysis.ChainStepBitBound

open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
open CountingMatroid.Analysis.ObservationRoundDrawSites





/-- INTERNAL: A capped draw width is bounded by the natural encoding length. -/
private theorem draw_width_le (v : ℕ) : (v - 1).log2 + 1 ≤ v.log2 + 1 := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le v 1)) 1

/-- INTERNAL: A ratio of two bounded state weights has a bounded draw width.
TEXLINE: main.tex:1382-1400 -/
private theorem ratio_width_le (old new : ℚ) (K : ℕ)
    (ho : binaryRatLength old ≤ 2 * K) (hn : binaryRatLength new ≤ 2 * K) :
    ((new / old).den - 1).log2 + 1 ≤ 4 * K := by
  have hr := binaryRatLength_div_le new old
  have hd := draw_width_le (new / old).den
  unfold binaryRatLength binaryNatLength at hr ho hn
  omega





end CountingMatroid.Analysis.ChainStepBitBound

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* this round · proved capped-uniform cursor growth and chain/stopped-site three-draw bounds; avoided an ill-typed simplified charged Boolean condition with a local transparency setting.
-/

end
set_option autoImplicit false

namespace CountingMatroid.Analysis.ChainStepBitBound
end CountingMatroid.Analysis.ChainStepBitBound
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.ChainStepBitBound

open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
open CountingMatroid.Analysis.ObservationRoundDrawSites

set_option backward.isDefEq.respectTransparency false in
/-- INTERNAL: Every successful chain step consumes one laziness bit and at
most three capped draws of bounded width, uniformly in the state and tape.
TEXLINE: main.tex:1392-1421 -/
theorem solution {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (tape : ℕ → Bool)
    (trials : ℕ) (q : ℚ) (weights : Multipliers n)
    (state : PairedSet n) (cursor K : ℕ)
    (hq : binaryRatLength 1 + n * binaryRatLength q ≤ K)
    (hw : ∀ i, binaryRatLength (weights i) ≤ K)
    (out : PairedSet n × ℕ)
    (h : (chainStep r o₁ o₂ tape trials q weights state cursor).val = some out) :
    out.2 ≤ cursor + (1 + 3 * trials * (4 * K + n + 1)) := by
  let W := 4 * K + n + 1
  have hnwidth : (n - 1).log2 + 1 ≤ W := by
    have hl : n.log2 ≤ n := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_le_self 2 n
    have hd := draw_width_le n
    dsimp [W]; omega
  have hdraw (v c : ℕ) (hv : (v - 1).log2 + 1 ≤ W) :
      (boundedUniform tape trials v c).val.2 ≤ c + trials * W :=
    (boundedUniform_cursor_le tape trials v c).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left trials hv) c)
  have hweight (x : PairedSet n) (kind : StateKind n) :=
    (PhaseChainWork.weightOfKind_work_size r o₁ o₂ q weights x kind K hq hw).2
  unfold chainStep at h
  dsimp only [Arlib.Computation.Charged.val_bind, fairBit, successor,
    Arlib.Computation.Charged.val_op] at h
  by_cases hh : tape cursor = true
  · rw [if_pos hh] at h
    have he := Option.some.inj h
    rw [← he]
    omega
  · rw [if_neg hh] at h
    simp +instances only [Arlib.Computation.Charged.val_bind] at h
    have hA := hdraw n (cursor + 1) hnwidth
    split at h
    · cases h
    · simp +instances only [Arlib.Computation.Charged.val_bind] at h
      have hB := hdraw n (boundedUniform tape trials n (cursor + 1)).val.2 hnwidth
      split at h
      · cases h
      · simp +instances only [Arlib.Computation.Charged.val_bind] at h
        split at h
        · simp +instances only [Arlib.Computation.Charged.val_bind, erasePaired, insertPaired,
            Arlib.Computation.Charged.val_opMany] at h
          split at h
          · have he := Option.some.inj h
            rw [← he]
            dsimp [W] at hA hB ⊢
            simp only [Nat.mul_assoc] at hA hB ⊢
            omega
          · simp +instances only [Arlib.Computation.Charged.val_bind] at h
            split at h
            · rename_i old new ho hn
              have hr := ratio_width_le old new K (hweight _ _ old ho) (hweight _ _ new hn)
              simp +instances only [Arlib.Computation.Charged.val_bind] at h
              split at h
              · simp +instances only [Arlib.Computation.Charged.val_bind, ratDiv,
                  rationalDenominator, rationalNumerator,
                  Arlib.Computation.Charged.val_opMany] at h
                have hC := hdraw (new / old).den
                  (boundedUniform tape trials n
                    (boundedUniform tape trials n (cursor + 1)).val.2).val.2
                  (by dsimp [W]; omega)
                split at h
                · cases h
                · simp +instances only [Arlib.Computation.Charged.val_bind] at h
                  split at h <;> have he := Option.some.inj h
                  all_goals rw [← he]; dsimp [W] at hA hB hC ⊢; simp only [Nat.mul_assoc] at hA hB hC ⊢; omega
              · have he := Option.some.inj h
                rw [← he]
                dsimp [W] at hA hB ⊢
                simp only [Nat.mul_assoc] at hA hB ⊢
                omega
            · cases h
        · cases h
