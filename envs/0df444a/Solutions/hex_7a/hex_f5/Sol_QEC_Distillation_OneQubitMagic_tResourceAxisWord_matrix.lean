-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.tResourceAxisWord_matrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T15:06:41.298034+00:00
-- url     : https://prove2.me/submissions/a620e5fd-813f-4551-9bff-8f3b86082fea

import Definitions.hex_d0.hex_06.Def_QEC_Distillation_Universality_SU2GeneratedDensity
import Mathlib.NumberTheory.Niven
import Definitions.hex_c4.hex_c0.Def_QEC_Distillation_Universality_TPhaseGeneratedUniversality
import Theorems.hex_57.hex_57.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_apply_one
import Theorems.hex_a5.hex_39.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_apply_zero
import Theorems.hex_a2.hex_f8.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_matrix
import Theorems.hex_97.hex_f4.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_mem_cliffordPhaseGenerators
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_38.hex_c4.Thm_QEC_Distillation_OneQubitMagic_phaseAmplitude_neg_pi_div_six
import Theorems.hex_e0.hex_b0.Thm_QEC_Distillation_OneQubitMagic_phaseGate_apply_one
import Theorems.hex_99.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseGate_apply_zero
import Theorems.hex_0f.hex_c4.Thm_QEC_Distillation_OneQubitMagic_phaseGate_matrix
import Theorems.hex_e7.hex_3d.Thm_QEC_Distillation_OneQubitMagic_phaseGate_mem_cliffordPhaseGenerators
import Theorems.hex_a5.hex_75.Thm_QEC_Distillation_OneQubitMagic_phaseInverseGate_matrix
import Theorems.hex_65.hex_2e.Thm_QEC_Distillation_OneQubitMagic_phaseShiftGate_apply_one
import Theorems.hex_0b.hex_24.Thm_QEC_Distillation_OneQubitMagic_phaseShiftGate_apply_zero
import Theorems.hex_f1.hex_54.Thm_QEC_Distillation_OneQubitMagic_phaseShiftGate_matrix
import Theorems.hex_ee.hex_e4.Thm_QEC_Distillation_OneQubitMagic_phaseShiftGate_mem_cliffordPhaseGenerators
import Theorems.hex_6c.hex_ef.Thm_QEC_Distillation_OneQubitMagic_phaseShiftGate_zero
import Theorems.hex_0d.hex_ec.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_apply
import Theorems.hex_11.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_symm_apply
import Theorems.hex_c6.hex_d9.Thm_QEC_Distillation_OneQubitMagic_phaseShiftTransport_apply
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_89.hex_cb.Thm_QEC_Distillation_phaseNormalize_matrix
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamardGate_apply_one
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamardGate_apply_zero
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamardGate_matrix
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamardGate_mem_cliffordPhaseGenerators
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseGate_apply_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseGate_apply_zero
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseGate_matrix
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseGate_mem_cliffordPhaseGenerators
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseInverseGate_matrix
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftGate_apply_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftGate_apply_zero
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftGate_matrix
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftGate_mem_cliffordPhaseGenerators
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftGate_zero
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftTransport_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Distillation.phaseNormalize_matrix
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


section
noncomputable section
namespace QEC
namespace Distillation
namespace OneQubitMagic
open GeneratedUniversality
private theorem tPhaseGeneratedSqrtTwoNeZeroComplex : (Real.sqrt 2 : Complex) ≠ 0 := by
  exact_mod_cast sqrt_two_pos.ne'
private theorem sqrt_two_sq_complex : (Real.sqrt 2 : Complex) ^ 2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2))
private theorem sqrt_three_sq_complex : (Real.sqrt 3 : Complex) ^ 2 = 3 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3))
end OneQubitMagic
end Distillation
end QEC
end
end

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open GeneratedUniversality
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution :
    (tResourceAxisWord : SingleQubitMatrix) =
      !![(3 / 4 : Complex) + (Real.sqrt 3 / 4 : Complex) * Complex.I,
          -(2 : Complex)⁻¹ * Complex.I;
         -(2 : Complex)⁻¹ * Complex.I,
          (3 / 4 : Complex) - (Real.sqrt 3 / 4 : Complex) * Complex.I] := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [tResourceAxisWord, tResourcePhaseAngle, phaseShiftGate,
      phaseShiftMatrix, hadamardGate, hadamardMatrix, phaseGate, phaseMatrix,
      phaseAmplitude_neg_pi_div_six]
    field_simp [tPhaseGeneratedSqrtTwoNeZeroComplex]
    ring_nf
    simp only [Complex.I_sq, hI3, Complex.I_pow_four]
    ring_nf
    try rw [sqrt_two_sq_complex]
    try rw [sqrt_three_sq_complex]
    try rw [show (Real.sqrt 3 : Complex) ^ 3 =
      (Real.sqrt 3 : Complex) * (Real.sqrt 3 : Complex) ^ 2 by ring,
      sqrt_three_sq_complex]
    ring
end QEC.Distillation.OneQubitMagic
