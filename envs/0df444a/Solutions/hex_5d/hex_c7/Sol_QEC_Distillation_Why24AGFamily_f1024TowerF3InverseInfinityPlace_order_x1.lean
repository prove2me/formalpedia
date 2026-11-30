-- Prove2me | solution 1 for QEC.Distillation.Why24AGFamily.f1024TowerF3InverseInfinityPlace_order_x1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:19:45.725364+00:00
-- url     : https://prove2.me/submissions/406fee77-c7e0-4ca6-8571-2b612d0a5f07

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.LocalSubring
import Definitions.hex_4d.hex_5f.Def_QEC_Coding_AlgebraicGeometry_Towers_ArtinSchreier
import Definitions.hex_eb.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Codes_Evaluation
import Definitions.hex_03.hex_8d.Def_QEC_Coding_AlgebraicGeometry_Codes_CodeDuality
import Definitions.hex_6e.hex_2f.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlaceDegree
import Definitions.hex_c2.hex_e9.Def_QEC_Coding_AlgebraicGeometry_Differentials_Differential
import Definitions.hex_3b.hex_8b.Def_QEC_Coding_AlgebraicGeometry_Differentials_DifferentialLocal
import Definitions.hex_f8.hex_e8.Def_QEC_Coding_AlgebraicGeometry_Places_FullConstantField
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
import Definitions.hex_d8.hex_94.Def_QEC_Coding_AlgebraicGeometry_Residues_Inverse_FibreDirectFactor
import Definitions.hex_69.hex_37.Def_QEC_Coding_AlgebraicGeometry_Places_InverseInfinityFibre
import Definitions.hex_9e.hex_c0.Def_QEC_Coding_AlgebraicGeometry_Residues_Local_ResidueProduct
import Definitions.hex_ac.hex_67.Def_QEC_Coding_AlgebraicGeometry_Places_RationalPlace
import Definitions.hex_8d.hex_46.Def_QEC_Coding_AlgebraicGeometry_Differentials_RatFuncDifferentialOrder
import Definitions.hex_77.hex_9b.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_PolarDegree
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Theorem
import Definitions.hex_ae.hex_08.Def_QEC_Coding_QuditQubitConversion_FiniteField
import Definitions.hex_e3.hex_e7.Def_QEC_Distillation_ConstantOverheadProtocol_WeightedTriorthogonalCSS
import Definitions.hex_c1.hex_ea.Def_QEC_Distillation_ConstantOverheadProtocol_AlgebraicGeometryFamily
import Theorems.hex_63.hex_ef.Thm_Ideal_Factors_quotientResidueEquiv_mk
import Theorems.hex_1a.hex_4d.Thm_QEC_Coding_AlgebraicGeometry_AffinePlace_globalPlace_order_of_integral_eq_multiplicity
import Theorems.hex_c7.hex_db.Thm_QEC_Coding_AlgebraicGeometry_Differential_coe_rationalAdicPolynomialDifferential
import Theorems.hex_d1.hex_7e.Thm_QEC_Coding_AlgebraicGeometry_DirectFactorResidueTransport_directFactorResidueEquiv_algebraMap
import Theorems.hex_5b.hex_f8.Thm_QEC_Coding_AlgebraicGeometry_DirectFactorSmithTraceResidue_directBaseResidueRationalAdicEquiv_quotientResidueEquiv
import Theorems.hex_27.hex_fe.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_zero
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_4c.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_rationalAdicPolynomialToValuationRing
import Theorems.hex_4b.hex_7d.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_globalAdeleSmulIntoDifferentialSpace_coe
import Theorems.hex_58.hex_1c.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_order_inv
import Theorems.hex_dd.hex_aa.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_polarDivisor_zero
import Theorems.hex_7f.hex_1a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalAdicIdealResidueEquiv_mk
import Theorems.hex_7c.hex_64.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalAdicResidueEquiv_mk
import Theorems.hex_ed.hex_92.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_none
import Theorems.hex_dc.hex_b9.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_some
import Theorems.hex_21.hex_16.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_order
import Theorems.hex_d9.hex_8c.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_valuation
import Theorems.hex_5a.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackage_valuation
import Theorems.hex_50.hex_04.Thm_QEC_Coding_AlgebraicGeometry_InverseAffinePlace_rationalInvolution_X
import Theorems.hex_36.hex_ec.Thm_QEC_Coding_AlgebraicGeometry_InverseFibreDirectFactor_directFactorGlobalPlace_infinityFibreEquiv
import Theorems.hex_93.hex_93.Thm_QEC_Coding_AlgebraicGeometry_InverseFibreDirectFactor_infinityFibreEquivDirectFactors_apply_asIdeal
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
import Theorems.hex_2c.hex_34.Thm_QEC_Coding_AlgebraicGeometry_agEvaluationLinearMap_apply
import Theorems.hex_a6.hex_33.Thm_QEC_Coding_AlgebraicGeometry_agWordStar_apply
import Theorems.hex_cc.hex_d2.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_add
import Theorems.hex_2e.hex_45.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_apply
import Theorems.hex_18.hex_ae.Thm_QEC_Coding_AlgebraicGeometry_entrywiseMatrixDerivation_one
import Theorems.hex_91.hex_3e.Thm_QEC_Coding_AlgebraicGeometry_entrywisePolynomialDerivative_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_5b.hex_97.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_xCode
import Theorems.hex_37.hex_e1.Thm_QEC_Coding_HypergraphProduct_binaryCSSCode_zCode
import Theorems.hex_db.hex_59.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary1
import Theorems.hex_6d.hex_91.Thm_QEC_Coding_HypergraphProduct_chainComplex_boundary2
import Theorems.hex_b9.hex_da.Thm_QEC_Coding_HypergraphProduct_mem_firstCode_iff
import Theorems.hex_de.hex_06.Thm_QEC_Coding_HypergraphProduct_mem_firstTransposeCode_iff
import Theorems.hex_a4.hex_d7.Thm_QEC_Coding_HypergraphProduct_mem_secondCode_iff
import Theorems.hex_dc.hex_46.Thm_QEC_Coding_HypergraphProduct_mem_secondTransposeCode_iff
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_b1.hex_35.Thm_QEC_Coding_why24U_apply
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm
import Theorems.hex_35.hex_69.Thm_QEC_Distillation_assembleTagged_extractBlock
import Theorems.hex_23.hex_33.Thm_QEC_Distillation_extractBlock_assembleTagged
import Theorems.hex_03.hex_5f.Thm_QEC_Distillation_mem_coordinateSupport
import Theorems.hex_cf.hex_a1.Thm_QEC_Distillation_taggedCczLinearEquiv_apply
import Theorems.hex_67.hex_d8.Thm_QEC_Distillation_taggedCczLinearEquiv_symm_apply
import Theorems.hex_19.hex_81.Thm_QEC_Distillation_taggedCczTransport_apply
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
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
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] Ideal.Factors.quotientResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.Differential.coe_rationalAdicPolynomialDifferential
attribute [local simp] QEC.Coding.AlgebraicGeometry.DirectFactorResidueTransport.directFactorResidueEquiv_algebraMap
attribute [local simp] QEC.Coding.AlgebraicGeometry.DirectFactorSmithTraceResidue.directBaseResidueRationalAdicEquiv_quotientResidueEquiv
attribute [local simp] QEC.Coding.AlgebraicGeometry.Divisor.degree_zero
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_rationalAdicPolynomialToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleSmulIntoDifferentialSpace_coe
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.polarDivisor_zero
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalAdicIdealResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalAdicResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_none
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_some
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_order
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackage_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.infinityFibreEquivDirectFactors_apply_asIdeal
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.agEvaluationLinearMap_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.agWordStar_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_add
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywiseMatrixDerivation_one
attribute [local simp] QEC.Coding.AlgebraicGeometry.entrywisePolynomialDerivative_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_xCode
attribute [local simp] QEC.Coding.HypergraphProduct.binaryCSSCode_zCode
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary1
attribute [local simp] QEC.Coding.HypergraphProduct.chainComplex_boundary2
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_firstTransposeCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondCode_iff
attribute [local simp] QEC.Coding.HypergraphProduct.mem_secondTransposeCode_iff
attribute [local simp] QEC.Coding.why24QuditZ_apply
attribute [local simp] QEC.Coding.why24U_apply
attribute [local simp] QEC.Distillation.assembleTagged_extractBlock
attribute [local simp] QEC.Distillation.extractBlock_assembleTagged
attribute [local simp] QEC.Distillation.mem_coordinateSupport
attribute [local simp] QEC.Distillation.taggedCczLinearEquiv_apply
attribute [local simp] QEC.Distillation.taggedCczLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.taggedCczTransport_apply
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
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
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.Why24AGFamily
open QEC.Coding
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
open QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
open scoped Polynomial.Bivariate WithZero
open Polynomial
noncomputable section
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024CharTwo
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024TowerF2CharTwo
attribute [local instance] QEC.Distillation.Why24AGFamily.f1024TowerF3CharTwo
namespace QEC.Distillation.Why24AGFamily
theorem _root_.solution
    (P : QEC.Coding.AlgebraicGeometry.InverseAffinePlace.infinityFibre
      (k := F1024) (F := F1024TowerF3)) :
    f1024TowerF3InverseInfinityOrder P
        (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1) =
      -((QEC.Coding.AlgebraicGeometry.InverseAffinePlace.infinityBasePrime F1024).ramificationIdx'
        P.1.asIdeal : ℤ) := by
  change @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
      f1024TowerF3DirectConstantAlgebra
      (f1024TowerF3InverseInfinityPlace P)
      (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1) = _
  let oldRationalAlgebra : Algebra F1024TowerF1 F1024TowerF3 := inferInstance
  let oldFunctionField : _root_.FunctionField F1024 F1024TowerF3 := inferInstance
  let oldSeparable : Algebra.IsSeparable F1024TowerF1 F1024TowerF3 := inferInstance
  have htransportX :
      QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedPolynomialMap
          (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3
          Polynomial.X = (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1)⁻¹ := by
    change QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedRationalMap
        (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3 RatFunc.X =
      (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1)⁻¹
    change algebraMap F1024TowerF1 F1024TowerF3
        (QEC.Coding.AlgebraicGeometry.InverseAffinePlace.rationalInvolution F1024
          RatFunc.X) =
      (algebraMap F1024TowerF2 F1024TowerF3
        (algebraMap F1024TowerF1 F1024TowerF2 RatFunc.X))⁻¹
    rw [QEC.Coding.AlgebraicGeometry.InverseAffinePlace.rationalInvolution_X,
      ← IsScalarTower.algebraMap_apply F1024TowerF1 F1024TowerF2 F1024TowerF3, map_inv₀]
  letI : Algebra F1024TowerF1 F1024TowerF3 :=
    QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedRationalAlgebra
      (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3
  letI : Algebra F1024[X] F1024TowerF3 :=
    QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedPolynomialAlgebra
      (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3
  letI : @IsScalarTower F1024[X] F1024TowerF1 F1024TowerF3
      RatFunc.instSMulOfFractionRingPolynomial
      (QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedRationalAlgebra
        (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3).toSMul
      (QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedPolynomialAlgebra
        (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3).toSMul :=
    QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedScalarTower
      (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3
  letI : _root_.FunctionField F1024 F1024TowerF3 :=
    QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedFunctionField
      (oldRationalAlgebra := oldRationalAlgebra) (oldFunctionField := oldFunctionField)
      F1024 F1024TowerF3
  letI : Algebra.IsSeparable F1024TowerF1 F1024TowerF3 :=
    QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedIsSeparable
      (oldRationalAlgebra := oldRationalAlgebra) (oldSeparable := oldSeparable)
      F1024 F1024TowerF3
  let inverseConstantAlgebra : Algebra F1024 F1024TowerF3 :=
    QEC.Coding.AlgebraicGeometry.AffinePlace.constantAlgebra F1024 F1024TowerF3
  let B : Type _ := _root_.FunctionField.ringOfIntegers F1024 F1024TowerF3
  letI : Module.IsTorsionFree F1024[X] B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (_root_.FunctionField.ringOfIntegers.algebraMap_injective F1024 F1024TowerF3)
  let e := QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.infinityFibreEquivDirectFactors
      (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3
  let Q := e P
  let x : B := algebraMap F1024[X] B Polynomial.X
  have hx : x ≠ 0 := by
    simpa only [x, map_zero] using
      (_root_.FunctionField.ringOfIntegers.algebraMap_injective F1024 F1024TowerF3).ne
        (Polynomial.X_ne_zero : (Polynomial.X : F1024[X]) ≠ 0)
  have hmap : Ideal.map (algebraMap F1024[X] B)
      (Polynomial.idealX F1024).asIdeal ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (Polynomial.idealX F1024).ne_bot
  have hspan : Ideal.span ({x} : Set B) =
      Ideal.map (algebraMap F1024[X] B) (Polynomial.idealX F1024).asIdeal := by
    dsimp only [x]
    calc
      Ideal.span ({algebraMap F1024[X] B Polynomial.X} : Set B) =
          Ideal.map (algebraMap F1024[X] B)
            (Ideal.span ({Polynomial.X} : Set F1024[X])) := by
        rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map (algebraMap F1024[X] B)
          (Polynomial.idealX F1024).asIdeal := by
        rw [Polynomial.idealX_span]
  have horder :
      @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
        inverseConstantAlgebra
        (QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
          (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
            F1024 F1024TowerF3 (Polynomial.idealX F1024) Q))
        (algebraMap F1024[X] F1024TowerF3 Polynomial.X) =
        ((Polynomial.idealX F1024).asIdeal.ramificationIdx' (Q : Ideal B) : ℤ) := by
    rw [IsScalarTower.algebraMap_apply F1024[X] B F1024TowerF3]
    change @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
        inverseConstantAlgebra
        (QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
          (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
            F1024 F1024TowerF3 (Polynomial.idealX F1024) Q))
        (algebraMap B F1024TowerF3 x) = _
    rw [QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace_order_of_integral_eq_multiplicity
      F1024 F1024TowerF3
      (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
        F1024 F1024TowerF3 (Polynomial.idealX F1024) Q) hx,
      QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace_asIdeal,
      hspan]
    exact_mod_cast
      (Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap
        (Ideal.Factors.isPrime (Polynomial.idealX F1024).asIdeal Q)).symm
  have hQ : (Q : Ideal B) = P.1.asIdeal := by
    dsimp only [Q, e]
    exact QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.infinityFibreEquivDirectFactors_apply_asIdeal
        (oldRationalAlgebra := oldRationalAlgebra)
        (oldFunctionField := oldFunctionField) (oldSeparable := oldSeparable)
        F1024 F1024TowerF3 P
  have hplace :
      QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
          (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
            F1024 F1024TowerF3 (Polynomial.idealX F1024) Q) =
        QEC.Coding.AlgebraicGeometry.InverseAffinePlace.globalPlace
          (oldRationalAlgebra := oldRationalAlgebra)
          (oldFunctionField := oldFunctionField) (oldSeparable := oldSeparable)
          F1024 F1024TowerF3 P :=
    QEC.Coding.AlgebraicGeometry.InverseFibreDirectFactor.directFactorGlobalPlace_infinityFibreEquiv
          (oldRationalAlgebra := oldRationalAlgebra)
          (oldFunctionField := oldFunctionField) (oldSeparable := oldSeparable)
          F1024 F1024TowerF3 P
  have hplace_order (u : F1024TowerF3) :
      @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
          f1024TowerF3DirectConstantAlgebra
          (f1024TowerF3InverseInfinityPlace P) u =
        @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
          inverseConstantAlgebra
          (QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
            (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
              F1024 F1024TowerF3 (Polynomial.idealX F1024) Q)) u := by
    change -WithZero.log
        ((QEC.Coding.AlgebraicGeometry.InverseAffinePlace.globalPlace
          (oldRationalAlgebra := oldRationalAlgebra)
          (oldFunctionField := oldFunctionField) (oldSeparable := oldSeparable)
          F1024 F1024TowerF3 P).valuation u) =
      -WithZero.log
        ((QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
          (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
            F1024 F1024TowerF3 (Polynomial.idealX F1024) Q)).valuation u)
    rw [← congrArg (fun V => V.valuation) hplace]
  calc
    @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
        f1024TowerF3DirectConstantAlgebra
        (f1024TowerF3InverseInfinityPlace P)
        (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1) =
        @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
          f1024TowerF3DirectConstantAlgebra
          (f1024TowerF3InverseInfinityPlace P)
          (algebraMap F1024[X] F1024TowerF3 Polynomial.X)⁻¹ := by
      change @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
          f1024TowerF3DirectConstantAlgebra
          (f1024TowerF3InverseInfinityPlace P)
          (algebraMap F1024TowerF2 F1024TowerF3 f1024TowerX1) =
        @QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
          f1024TowerF3DirectConstantAlgebra
          (f1024TowerF3InverseInfinityPlace P)
          (QEC.Coding.AlgebraicGeometry.InverseAffinePlace.transportedPolynomialMap
            (oldRationalAlgebra := oldRationalAlgebra) F1024 F1024TowerF3 Polynomial.X)⁻¹
      rw [htransportX, inv_inv]
    _ = -@QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
        f1024TowerF3DirectConstantAlgebra
        (f1024TowerF3InverseInfinityPlace P)
        (algebraMap F1024[X] F1024TowerF3 Polynomial.X) :=
      @QEC.Coding.AlgebraicGeometry.GlobalPlace.order_inv F1024 F1024TowerF3 _ _ _
        f1024TowerF3DirectConstantAlgebra
        (f1024TowerF3InverseInfinityPlace P) _
    _ = -@QEC.Coding.AlgebraicGeometry.GlobalPlace.order F1024 F1024TowerF3 _ _ _
        inverseConstantAlgebra
        (QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace F1024 F1024TowerF3
          (QEC.Coding.AlgebraicGeometry.DirectIntegralDifferentialResidue.directFactorPlace
            F1024 F1024TowerF3 (Polynomial.idealX F1024) Q))
        (algebraMap F1024[X] F1024TowerF3 Polynomial.X) := by
      rw [hplace_order]
    _ = -((QEC.Coding.AlgebraicGeometry.InverseAffinePlace.infinityBasePrime F1024).ramificationIdx'
        P.1.asIdeal : ℤ) := by
      rw [horder, hQ]
end QEC.Distillation.Why24AGFamily
