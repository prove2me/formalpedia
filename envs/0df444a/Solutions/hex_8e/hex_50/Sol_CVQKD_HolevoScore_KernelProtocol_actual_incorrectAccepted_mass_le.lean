-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:36.866062+00:00
-- url     : https://prove2.me/submissions/9c5726f2-97e3-4d70-817b-cd62115d5ac0

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a9.hex_7c.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_trace_eq
import Theorems.hex_38.hex_f1.Thm_CVQKD_Parallel_Reconciliation_randomizedSelectionKernel_total_weight
import Theorems.hex_69.hex_03.Thm_CVQKD_Parallel_Reconciliation_sum_verificationBadWeight_le

noncomputable section

section
/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
namespace KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
/-- Actual incorrect accepted verification is exactly the generic collision
restriction, with a guess that has no verification-seed argument. -/
private theorem actualBadWeight_eq (z : RawTargets n) (f : F) (xy : Records n) :
    verificationBadWeight P.seedProbability (fun _ : Records n => z) (P.guess z)
      P.verification (P.actualAcceptanceWeight z) f xy =
        if P.accepted z f xy ∧ P.guess z xy ≠ some z then P.seedProbability f else 0 := by
  by_cases ha : P.accepted z f xy
  · have haccept := ha
    obtain ⟨hb, zhat, hg, hv, hc⟩ := ha
    by_cases hz : z = zhat
    · subst zhat
      simp [verificationBadWeight, wrongVerificationSet, hg, haccept]
    · have hgneq : P.guess z xy ≠ some z := by
        rw [hg]
        simpa only [ne_eq, Option.some.injEq] using Ne.symm hz
      have hwrong : xy ∈ wrongVerificationSet (fun _ : Records n => z) (P.guess z)
          P.verification f := ⟨zhat, hg, hz, hv.symm⟩
      simp [verificationBadWeight, actualAcceptanceWeight, Set.indicator_of_mem hwrong, haccept, hgneq]
  · by_cases hwrong : xy ∈ wrongVerificationSet (fun _ : Records n => z) (P.guess z)
        P.verification f <;> simp [verificationBadWeight, actualAcceptanceWeight, ha, hwrong]

/-- At each complete record, average the two-universal bound over fresh
uniform raw targets. The resulting actual bad-output weight is ≤2^(-r_ver). -/
private theorem badKernel_total_le (xy : Records n) :
    (∑ i, P.badKernel.weight i xy) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
  change (∑ i, (randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2) (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p ∧ P.guess a.1 p ≠ some a.1})
    (fun a => (P.measurableSet_accepted a.1 a.2).inter
      (((measurableSet_singleton (some a.1)).preimage (P.measurable_guess a.1)).compl))).weight i xy) ≤ _
  rw [randomizedSelectionKernel_total_weight, Fintype.sum_prod_type]
  let u : ℝ := ((2 : ℝ) ^ (2*n))⁻¹
  calc
    _ = ∑ z, u * ∑ f, verificationBadWeight P.seedProbability (fun _ : Records n => z)
        (P.guess z) P.verification (P.actualAcceptanceWeight z) f xy := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [P.actualBadWeight_eq]
      dsimp [jointSeedProbability, u]
      split_ifs <;> simp
    _ ≤ ∑ _z : RawTargets n, u * (2 : ℝ) ^ (-(r : ℤ)) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [u]; positivity)
      exact sum_verificationBadWeight_le P.seedProbability P.seed_nonneg
        (fun _ : Records n => z) (P.guess z) P.verification
        (P.actualAcceptanceWeight z) (P.actualAcceptanceWeight_le_one z)
        ((2 : ℝ) ^ (-(r : ℤ))) (by positivity)
        (by
          intro z z' hzz
          convert! P.twoUniversal z z' hzz using 1
          apply Finset.sum_congr rfl
          intro f _
          by_cases hc : P.verification f z = P.verification f z' <;> simp [hc]) xy
    _ = (2 : ℝ) ^ (-(r : ℤ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [rawTargets_card n P.divisible]
      simp only [Nat.cast_pow, Nat.cast_ofNat, u]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
end KernelProtocol
end CVQKD.HolevoScore
end

/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem solution
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hwm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    (∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i)) ≤
      (2 : ℝ) ^ (-(r : ℤ)) := by
  have hm : AEStronglyMeasurable (fun xy => ∑ i, P.badKernel.weight i xy) (recordMeasure n) :=
    (Finset.measurable_sum _ (fun i _ => P.badKernel.measurable i)).aestronglyMeasurable
  have hb : ∀ᵐ xy ∂recordMeasure n, ‖∑ i, P.badKernel.weight i xy‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro xy
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => P.badKernel.nonneg i xy))]
    exact P.badKernel.total_le_one xy
  have hi := (traceCLM.integrable_comp hwi).bdd_smul 1 hm hb
  change Integrable (fun xy => (∑ i, P.badKernel.weight i xy) * realTrace (w xy))
    (recordMeasure n) at hi
  rw [FiniteClassicalKernel.mapDensity_trace_eq _ hwi hwp]
  calc
    _ ≤ ∫ xy, (2 : ℝ) ^ (-(r : ℤ)) * realTrace (w xy) ∂recordMeasure n := by
      apply integral_mono_ae hi
        ((traceCLM.integrable_comp hwi).const_mul ((2 : ℝ) ^ (-(r : ℤ))))
      filter_upwards [hwp] with xy hxy
      exact mul_le_mul_of_nonneg_right (P.badKernel_total_le xy) hxy.trace_nonneg
    _ = (2 : ℝ) ^ (-(r : ℤ)) * ∫ xy, realTrace (w xy) ∂recordMeasure n := integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
      (mul_le_mul_of_nonneg_left hwm (by positivity)).trans_eq (mul_one _)
