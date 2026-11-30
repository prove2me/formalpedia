-- Prove2me | solution 1 for QEC.Coding.FiniteFieldPauli.extendLocalToRegister_selectedShift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:26:34.549596+00:00
-- url     : https://prove2.me/submissions/3a457c82-ae63-43ae-89bc-dfefa1f4d1be

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_3b.hex_98.Def_QEC_Semantics_ErrorCorrection_FiniteAlphabetLocality
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Definitions.hex_2c.hex_90.Def_QEC_Coding_QLDPC_BPTMeasurementDistance
import Definitions.hex_e1.hex_7e.Def_QEC_Semantics_ErrorCorrection_QuditMatrixElements
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Definitions.hex_42.hex_99.Def_QEC_Coding_Stabilizer_FiniteFieldPauli
import Theorems.hex_5e.hex_05.Thm_QEC_Coding_FiniteFieldPauli_shift_basis
import Theorems.hex_ce.hex_c9.Thm_QEC_Coding_FiniteFieldPauli_registerUnitary_symm_apply_basis
import Theorems.hex_7d.hex_38.Thm_QEC_Coding_FiniteFieldPauli_selectedShift_apply_basis
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_18.hex_99.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_blockLength_eq_card
import Theorems.hex_3a.hex_bf.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_incidence_iff_mem_region
import Theorems.hex_2c.hex_3c.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_mem_variableSupport_iff_mem_region
import Theorems.hex_44.hex_f4.Thm_QEC_QLDPC_FiniteQuditCheck_globalOperator_eq_extendLocalToRegister
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_19.hex_06.Thm_QEC_Semantics_FiniteAlphabet_registerUnitary_apply_basis
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_1f.hex_11.Thm_QEC_Semantics_QuditSubsystem_registerFactorization_apply_basis
import Theorems.hex_7a.hex_05.Thm_QEC_Semantics_QuditSubsystem_registerFactorization_symm_apply_basis
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.FiniteQuditCheck.globalOperator_eq_extendLocalToRegister
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.blockLength_eq_card
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.incidence_iff_mem_region
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.mem_variableSupport_iff_mem_region
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.FiniteFieldPauli
open Classical
universe u v
variable {F : Type u} {ι : Type v} [Field F] [Fintype F] [Fintype ι]
set_option maxRecDepth 4096
namespace QEC.Coding.FiniteFieldPauli
theorem _root_.solution
    {ι' : Type u} [Fintype ι']
    (S : @Semantics.QuditSubsystem ι' inferInstance (Classical.decEq ι')
      (fun _ : ι' => Fintype.card F))
    (x : Word F ι') (hx : ∀ j, j ∉ S.selected → x j = 0) :
    S.extendLocalToRegister (selectedShift S x) =
      (registerUnitary (F := F) (ι' := ι')).conjOperator (shift x) := by
  let _ : DecidableEq ι' := Classical.decEq ι'
  apply (EuclideanSpace.basisFun
    (Semantics.Qudit.Label (fun _ : ι' => Fintype.card F)) Complex).toBasis.ext
  intro labels
  let a : Word F ι' := (fieldLabelEquiv (F := F)).symm labels
  have hlabels : labels = fieldLabelEquiv (F := F) a := by
    exact ((fieldLabelEquiv (F := F)).apply_symm_apply labels).symm
  rw [hlabels]
  change S.extendLocalToRegister (selectedShift S x)
      (EuclideanSpace.basisFun _ Complex (fieldLabelEquiv (F := F) a)) =
    (registerUnitary (F := F) (ι' := ι')).conjOperator (shift x)
      (EuclideanSpace.basisFun _ Complex (fieldLabelEquiv (F := F) a))
  unfold Semantics.QuditSubsystem.extendLocalToRegister
  rw [Semantics.UnitaryTransport.conjOperator_apply]
  simp only [Semantics.UnitaryTransport.symm_toLinearEquiv,
    LinearEquiv.symm_symm]
  rw [
    S.registerFactorization_apply_basis,
    splitLabel_fieldLabelEquiv_first,
    splitLabel_fieldLabelEquiv_second,
    S.extendLocal_apply_tmul,
    selectedShift_apply_basis]
  change S.registerFactorization.symm
      ((EuclideanSpace.basisFun _ Complex
          (fieldLabelEquiv (F := F)
            (restrictWordToRegion S a - restrictWordToRegion S x))) ⊗ₜ[Complex]
        (EuclideanSpace.basisFun _ Complex
          (fieldLabelEquiv (F := F) (restrictWordToComplement S a)))) = _
  have hfactor := S.registerFactorization_symm_apply_basis
    (fieldLabelEquiv (F := F)
        (restrictWordToRegion S a - restrictWordToRegion S x),
      fieldLabelEquiv (F := F) (restrictWordToComplement S a))
  change S.registerFactorization.symm.toLinearEquiv
      ((EuclideanSpace.basisFun _ Complex
          (fieldLabelEquiv (F := F)
            (restrictWordToRegion S a - restrictWordToRegion S x))) ⊗ₜ[Complex]
        (EuclideanSpace.basisFun _ Complex
          (fieldLabelEquiv (F := F) (restrictWordToComplement S a)))) = _
  rw [hfactor]
  have hLabel : S.recombineLabel
      (fieldLabelEquiv (F := F)
          (restrictWordToRegion S a - restrictWordToRegion S x),
        fieldLabelEquiv (F := F) (restrictWordToComplement S a)) =
      fieldLabelEquiv (F := F) (a - x) := by
    funext j
    by_cases hj : j ∈ S.selected
    · simp [Semantics.QuditSubsystem.recombineLabel, hj,
        restrictWordToRegion, fieldLabelEquiv]
    · simp [Semantics.QuditSubsystem.recombineLabel, hj,
        restrictWordToComplement, fieldLabelEquiv, hx j hj]
  rw [hLabel]
  rw [Semantics.UnitaryTransport.conjOperator_apply]
  have hinv : (registerUnitary (F := F) (ι' := ι')).toLinearEquiv.symm
      (EuclideanSpace.basisFun _ Complex (fieldLabelEquiv (F := F) a)) =
      EuclideanSpace.basisFun _ Complex a := by
    change (registerUnitary (F := F) (ι' := ι')).symm
      (EuclideanSpace.basisFun _ Complex (fieldLabelEquiv (F := F) a)) = _
    exact registerUnitary_symm_apply_basis (F := F) a
  rw [hinv, shift_basis]
  exact (Semantics.FiniteAlphabet.registerUnitary_apply_basis F ι' (a - x)).symm
end QEC.Coding.FiniteFieldPauli
