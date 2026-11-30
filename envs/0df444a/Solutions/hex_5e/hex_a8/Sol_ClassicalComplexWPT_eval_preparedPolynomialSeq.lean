-- Prove2me | solution 1 for ClassicalComplexWPT.eval_preparedPolynomialSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:15:26.034688+00:00
-- url     : https://prove2.me/submissions/df95249e-a1af-4863-99f5-9bcfaa1980ff

import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
import Definitions.hex_c4.hex_6a.Def_ClassicalComplexWPT_L1PowerSeries
import Definitions.hex_8c.hex_30.Def_ClassicalComplexWPT_Basic
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Mathlib.Analysis.Analytic.Uniqueness
import Definitions.hex_fd.hex_4d.Def_ClassicalComplexWPT_PreparationUniqueness
import Theorems.hex_35.hex_9f.Thm_ClassicalComplexWPT_constantOneSeq_apply
import Theorems.hex_ef.hex_55.Thm_ClassicalComplexWPT_convolution_constantOneSeq
import Theorems.hex_9a.hex_6b.Thm_ClassicalComplexWPT_preparedTailSeq_apply_fin
import Theorems.hex_c1.hex_37.Thm_ClassicalComplexWPT_seqHighShift_preparedTailSeq
import Theorems.hex_42.hex_ba.Thm_ClassicalComplexWPT_seqLowShift_constantOneSeq
import Theorems.hex_06.hex_68.Thm_ClassicalComplexWPT_evalL1PowerSeries_add_local
import Theorems.hex_b7.hex_18.Thm_ClassicalComplexWPT_evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero
import Theorems.hex_d8.hex_d5.Thm_ClassicalComplexWPT_evalL1PowerSeries_monomialSeq
import Theorems.hex_9e.hex_bb.Thm_ClassicalComplexWPT_lastAxis_apply
import Theorems.hex_46.hex_fb.Thm_ClassicalComplexWPT_lastSlice_zero
import Theorems.hex_6e.hex_c5.Thm_ClassicalComplexWPT_monomial_zero
import Theorems.hex_1f.hex_3b.Thm_ClassicalComplexWPT_normalizedOriginCoeffs_apply
import Theorems.hex_06.hex_5f.Thm_ClassicalComplexWPT_originWeightedCoeffs_apply
import Theorems.hex_5b.hex_55.Thm_ClassicalComplexWPT_seqDivisionOperatorInput_apply
import Theorems.hex_90.hex_04.Thm_ClassicalComplexWPT_seqDivisionPerturbationMap_apply
import Theorems.hex_65.hex_28.Thm_ClassicalComplexWPT_seqDivisionRhsInput_apply
import Theorems.hex_8e.hex_e0.Thm_ClassicalComplexWPT_seqHighShift_divisionRemainder
import Theorems.hex_35.hex_8b.Thm_ClassicalComplexWPT_seqHighShift_divisionRemainderGlobal
import Theorems.hex_92.hex_65.Thm_ClassicalComplexWPT_weightedLastCoeffs_apply
attribute [local simp] ClassicalComplexWPT.lastAxis_apply
attribute [local simp] ClassicalComplexWPT.lastSlice_zero
attribute [local simp] ClassicalComplexWPT.monomial_zero
attribute [local simp] ClassicalComplexWPT.normalizedOriginCoeffs_apply
attribute [local simp] ClassicalComplexWPT.originWeightedCoeffs_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionOperatorInput_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionPerturbationMap_apply
attribute [local simp] ClassicalComplexWPT.seqDivisionRhsInput_apply
attribute [local simp] ClassicalComplexWPT.seqHighShift_divisionRemainder
attribute [local simp] ClassicalComplexWPT.seqHighShift_divisionRemainderGlobal
attribute [local simp] ClassicalComplexWPT.weightedLastCoeffs_apply


attribute [local simp] ClassicalComplexWPT.constantOneSeq_apply
attribute [local simp] ClassicalComplexWPT.convolution_constantOneSeq
attribute [local simp] ClassicalComplexWPT.preparedTailSeq_apply_fin
attribute [local simp] ClassicalComplexWPT.seqHighShift_preparedTailSeq

set_option autoImplicit true
open Filter
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
namespace ClassicalComplexWPT
theorem _root_.solution {n d : ℕ} (r : ℝ≥0) (hr : 0 < r)
    (a : Fin d → Base n → ℂ) (z : Base n) {w : ℂ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries (seqLowShift d constantOneSeq + preparedTailSeq r d a z) w =
      (((r : ℂ) ^ d)⁻¹) * preparedPolynomial d a (z, (r : ℂ) * w) := by
  rw [evalL1PowerSeries_add_local, seqLowShift_constantOneSeq,
    evalL1PowerSeries_monomialSeq d hw]
  rw [evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero d _
    (seqHighShift_preparedTailSeq r a z) hw]
  rw [preparedPolynomial]
  simp only [preparedTailSeq_apply_fin, mul_pow]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hrC), one_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    ring
end ClassicalComplexWPT
