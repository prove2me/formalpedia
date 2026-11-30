-- Prove2me | solution 1 for QEC.Distillation.subgroup_isOpen_of_contains_nonparallel_axisCircles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T15:23:30.238209+00:00
-- url     : https://prove2.me/submissions/34452b35-0228-4117-92b3-625433d76c13

import Definitions.hex_24.hex_47.Def_QEC_Distillation_Universality_SU2AxisCircle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.CrossProduct
import Definitions.hex_28.hex_b5.Def_QEC_Distillation_Universality_SU2NonparallelAxes
import Theorems.hex_cb.hex_23.Thm_QEC_Distillation_alternatingAxisWord_mem
import Theorems.hex_0f.hex_6e.Thm_QEC_Distillation_continuous_specialScalar
import Theorems.hex_fd.hex_36.Thm_QEC_Distillation_continuous_specialVector
import Theorems.hex_58.hex_be.Thm_QEC_Distillation_specialScalar_alternatingAxisWord
import Theorems.hex_b4.hex_40.Thm_QEC_Distillation_specialVector_alternatingAxisWord
import Theorems.hex_93.hex_01.Thm_QEC_Distillation_alternatingWordBase_mem_positiveSet
import Theorems.hex_12.hex_bc.Thm_QEC_Distillation_alternatingWordBase_mem_positiveLocalHomeomorph_source
import Theorems.hex_37.hex_d1.Thm_QEC_Distillation_exists_alternatingAxisWord_of_mem_positiveLocalTarget
import Theorems.hex_57.hex_57.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_apply_one
import Theorems.hex_a5.hex_39.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_apply_zero
import Theorems.hex_a2.hex_f8.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_matrix
import Theorems.hex_97.hex_f4.Thm_QEC_Distillation_OneQubitMagic_hadamardGate_mem_cliffordPhaseGenerators
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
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



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open Matrix
namespace QEC.Distillation
theorem _root_.solution
    (K : Subgroup SingleQubitSpecialUnitary) (axis axis' : UnitBlochAxis)
    (hnonparallel : axis.Nonparallel axis')
    (haxis : ∀ t : AddCircle (2 * Real.pi), axisCircleSU axis t ∈ K)
    (haxis' : ∀ t : AddCircle (2 * Real.pi), axisCircleSU axis' t ∈ K) :
    IsOpen (K : Set SingleQubitSpecialUnitary) := by
  let H := alternatingWordPositiveLocalHomeomorph axis axis' hnonparallel
  let V : Set SingleQubitSpecialUnitary :=
    {U | 0 < specialScalar U ∧ specialVector U ∈ H.target}
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const continuous_specialScalar).inter
      (continuous_specialVector.isOpen_preimage H.target H.open_target)
  let W := alternatingAxisWord axis axis' 0 (Real.pi / 4) 0
  have hbaseSource : alternatingWordBase ∈ H.source := by
    simpa [H] using
      (alternatingWordBase_mem_positiveLocalHomeomorph_source axis axis' hnonparallel)
  have hbaseTarget : alternatingWordMap axis axis' alternatingWordBase ∈ H.target :=
    H.map_source hbaseSource
  have hWscalar : 0 < specialScalar W := by
    rw [specialScalar_alternatingAxisWord]
    exact alternatingWordBase_mem_positiveSet axis axis'
  have hWvector : specialVector W =
      alternatingWordMap axis axis' alternatingWordBase := by
    exact specialVector_alternatingAxisWord axis axis' 0 (Real.pi / 4) 0
  have hWV : W ∈ V := ⟨hWscalar, by simpa [hWvector] using hbaseTarget⟩
  have hVK : V ⊆ K := by
    intro U hU
    obtain ⟨p, hp⟩ :=
      exists_alternatingAxisWord_of_mem_positiveLocalTarget axis axis' hnonparallel U hU.1 hU.2
    rw [← hp]
    exact alternatingAxisWord_mem K axis axis' haxis haxis' (p 0) (p 1) (p 2)
  apply Subgroup.isOpen_of_mem_nhds K
  exact Filter.mem_of_superset (hVopen.mem_nhds hWV) hVK
end QEC.Distillation
