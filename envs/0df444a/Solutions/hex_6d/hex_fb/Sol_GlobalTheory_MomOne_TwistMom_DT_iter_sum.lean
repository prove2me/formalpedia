-- Prove2me | solution 1 for GlobalTheory.MomOne.TwistMom.DT_iter_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:34.826926+00:00
-- url     : https://prove2.me/submissions/fc932019-330d-4723-b641-e649c9679419

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJets
import Theorems.hex_1f.hex_67.Thm_GlobalTheory_MomOne_TwistMom_DT_one_add_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TwistMom
open GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.TwistMom
theorem _root_.solution (s : Finset ℕ) (c : ℕ → ℂ_[q]) (k : ℕ) :
    DT^[k] (∑ j ∈ s, C (c j) * (1 + X) ^ j) = ∑ j ∈ s, C (c j * (j : ℂ_[q]) ^ k) * (1 + X) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, DT, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := DT_one_add_pow (c j * (j : ℂ_[q]) ^ k) j
    rw [DT] at this
    rw [this, pow_succ, mul_assoc]
end GlobalTheory.MomOne.TwistMom
