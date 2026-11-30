-- Prove2me | solution 1 for OAI.CubicEisenstein.cubicUnitGaussSum_prime_power_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T23:29:59.897885+00:00
-- url     : https://prove2.me/submissions/f8158238-c761-4cac-aec2-eedead8c92ad

import Definitions.hex_d6.hex_46.Def_OAI_NumberTheory_DirichletL_Eisenstein_CuspAverage
import Definitions.hex_e0.hex_18.Def_OAI_NumberTheory_DirichletL_Eisenstein_BesselMellinTransform
import Theorems.hex_5f.hex_e6.Thm_OAI_CubicEisenstein_cubicSymbol_pow_denominator
import Theorems.hex_54.hex_5c.Thm_OAI_CubicEisenstein_primeCubicMulChar_mk
import Theorems.hex_10.hex_ed.Thm_OAI_CubicEisenstein_quotientTrace_mk_product
import Theorems.hex_c9.hex_b6.Thm_OAI_CubicEisenstein_conductorReduction_prime_power_unit
import Theorems.hex_71.hex_14.Thm_OAI_ActualEisensteinCubic_principalSexticRow_mk
import Theorems.hex_c6.hex_26.Thm_OAI_CanonicalCubeSeparation_cubeFrequencyFactor_norm
import Theorems.hex_41.hex_90.Thm_OAI_CanonicalCubeSeparation_radiusIter_succ
import Theorems.hex_bf.hex_a6.Thm_OAI_CanonicalCubeSeparation_radiusIter_zero
import Theorems.hex_56.hex_a3.Thm_OAI_CanonicalCubeSeparation_sourceLogProfile_apply
import Theorems.hex_58.hex_ec.Thm_OAI_CanonicalRowCompletion_cubeIndex_apply
import Theorems.hex_39.hex_87.Thm_OAI_CompletedHeight_completedT_normHeight_norm
import Theorems.hex_85.hex_a3.Thm_OAI_CompletedHeight_shortCompletedSum_normHeight_norm
import Theorems.hex_6f.hex_4f.Thm_OAI_CubicEisenstein_finiteCubicMultiplier_coe
import Theorems.hex_ea.hex_e6.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_apply
import Theorems.hex_49.hex_13.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_source
import Theorems.hex_43.hex_40.Thm_OAI_CubicEisenstein_integralComplexMatrix_apply
import Theorems.hex_17.hex_a3.Thm_OAI_CubicEisenstein_kernelLocalLift_symm
import Theorems.hex_ef.hex_54.Thm_OAI_CubicEisenstein_kernelQuotientChart_symm
import Theorems.hex_dc.hex_3b.Thm_OAI_CubicEisenstein_kernelTruncatedWeight_apply
import Theorems.hex_2f.hex_59.Thm_OAI_CubicEisenstein_spatialTriple_one
import Theorems.hex_ba.hex_0c.Thm_OAI_CubicEisenstein_spatialTriple_two
import Theorems.hex_d3.hex_4a.Thm_OAI_CubicEisenstein_spatialTriple_zero
import Theorems.hex_21.hex_12.Thm_OAI_CubicReflectionKernel_logSchwartz_apply
import Theorems.hex_fa.hex_0f.Thm_OAI_EisensteinSchwartzPoisson_halfEulerIterateCLM_apply
import Theorems.hex_82.hex_dc.Thm_OAI_EisensteinSchwartzPoisson_paperFourierRayCLM_apply
import Theorems.hex_8e.hex_96.Thm_OAI_EisensteinSchwartzPoisson_paperRealRayCLM_apply
import Theorems.hex_88.hex_ab.Thm_OAI_EisensteinSchwartzPoisson_verticalSlice_apply
import Theorems.hex_fc.hex_60.Thm_OAI_FiniteGaussPhase_productElementCRT_mk
import Theorems.hex_55.hex_4d.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_nonunit
import Theorems.hex_59.hex_50.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_unit
import Theorems.hex_fe.hex_00.Thm_OAI_FirstPassCubeLabels_coreRayTwist_prod
import Theorems.hex_c2.hex_69.Thm_OAI_FirstPassCubeLabels_twisted_core_product
import Theorems.hex_80.hex_bf.Thm_OAI_GaussianShiftedPartition_representative_spec
import Theorems.hex_e5.hex_86.Thm_OAI_IdealGaussCRT_quotientProdEquivPi_mk
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_a4.hex_ad.Thm_OAI_InitialMeanSquare_initialLogProfile_apply
import Theorems.hex_7e.hex_77.Thm_OAI_JointLogSeparation_frequencyTwist_apply
import Theorems.hex_25.hex_53.Thm_OAI_JointLogSeparation_frequencyTwist_norm
import Theorems.hex_05.hex_e5.Thm_OAI_JointLogSeparation_frequencyTwist_twice
import Theorems.hex_21.hex_f9.Thm_OAI_LocalLogFourier_positiveLogProfile_apply
import Theorems.hex_e1.hex_29.Thm_OAI_QuadraticGaussRay_residueQuotientFour_mk
import Theorems.hex_33.hex_58.Thm_OAI_QuadraticInitialBound_annularSieveCutoff_apply
import Theorems.hex_0d.hex_6f.Thm_OAI_QuadraticInitialBound_annularSieveCutoff_zero
import Theorems.hex_c9.hex_cb.Thm_OAI_QuadraticInitialBound_sieveCutoff_apply
import Theorems.hex_79.hex_8b.Thm_OAI_SecondPassArithmetic_GlobalSecondData_append_first
import Theorems.hex_5a.hex_a9.Thm_OAI_SecondPassArithmetic_GlobalSecondData_first_append
import Theorems.hex_0d.hex_5c.Thm_OAI_SecondPassArithmetic_GlobalSecondData_source_append
import Theorems.hex_9d.hex_39.Thm_OAI_SecondPassArithmetic_secondSupportTuple_newLabel
import Theorems.hex_c4.hex_95.Thm_OAI_SecondPassArithmetic_secondSupportTuple_newRow
import Theorems.hex_19.hex_01.Thm_OAI_SecondPassIntegration_conjugateProfile_apply
import Theorems.hex_8e.hex_4d.Thm_OAI_SixthPowerAverage_outsideWeight_zero
import Theorems.hex_81.hex_a4.Thm_OAI_SixthPowerAverage_weightedCoeff_zero
import Theorems.hex_ca.hex_41.Thm_OAI_SixthPowerAverage_weightedMoebius_zero
import Theorems.hex_d6.hex_cc.Thm_OAI_SmoothMobiusCorrection_mem_primeSet
import Theorems.hex_df.hex_56.Thm_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_L2Compactness_smoothBCF_apply
attribute [local simp] OAI.ActualEisensteinCubic.principalSexticRow_mk
attribute [local simp] OAI.CanonicalCubeSeparation.cubeFrequencyFactor_norm
attribute [local simp] OAI.CanonicalCubeSeparation.radiusIter_succ
attribute [local simp] OAI.CanonicalCubeSeparation.radiusIter_zero
attribute [local simp] OAI.CanonicalCubeSeparation.sourceLogProfile_apply
attribute [local simp] OAI.CanonicalRowCompletion.cubeIndex_apply
attribute [local simp] OAI.CompletedHeight.completedT_normHeight_norm
attribute [local simp] OAI.CompletedHeight.shortCompletedSum_normHeight_norm
attribute [local simp] OAI.CubicEisenstein.finiteCubicMultiplier_coe
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_apply
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_source
attribute [local simp] OAI.CubicEisenstein.integralComplexMatrix_apply
attribute [local simp] OAI.CubicEisenstein.kernelLocalLift_symm
attribute [local simp] OAI.CubicEisenstein.kernelQuotientChart_symm
attribute [local simp] OAI.CubicEisenstein.kernelTruncatedWeight_apply
attribute [local simp] OAI.CubicEisenstein.spatialTriple_one
attribute [local simp] OAI.CubicEisenstein.spatialTriple_two
attribute [local simp] OAI.CubicEisenstein.spatialTriple_zero
attribute [local simp] OAI.CubicReflectionKernel.logSchwartz_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.halfEulerIterateCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperFourierRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperRealRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.verticalSlice_apply
attribute [local simp] OAI.FiniteGaussPhase.productElementCRT_mk
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_nonunit
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_unit
attribute [local simp] OAI.FirstPassCubeLabels.coreRayTwist_prod
attribute [local simp] OAI.FirstPassCubeLabels.twisted_core_product
attribute [local simp] OAI.IdealGaussCRT.quotientProdEquivPi_mk
attribute [local simp] OAI.IdealGaussCRT.traceProdChar_mk
attribute [local simp] OAI.InitialMeanSquare.initialLogProfile_apply
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_apply
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_norm
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_twice
attribute [local simp] OAI.LocalLogFourier.positiveLogProfile_apply
attribute [local simp] OAI.QuadraticGaussRay.residueQuotientFour_mk
attribute [local simp] OAI.QuadraticInitialBound.annularSieveCutoff_apply
attribute [local simp] OAI.QuadraticInitialBound.annularSieveCutoff_zero
attribute [local simp] OAI.QuadraticInitialBound.sieveCutoff_apply
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.append_first
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.first_append
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.source_append
attribute [local simp] OAI.SecondPassArithmetic.secondSupportTuple_newLabel
attribute [local simp] OAI.SecondPassArithmetic.secondSupportTuple_newRow
attribute [local simp] OAI.SecondPassIntegration.conjugateProfile_apply
attribute [local simp] OAI.SixthPowerAverage.outsideWeight_zero
attribute [local simp] OAI.SixthPowerAverage.weightedCoeff_zero
attribute [local simp] OAI.SixthPowerAverage.weightedMoebius_zero
attribute [local simp] OAI.SmoothMobiusCorrection.mem_primeSet
attribute [local simp] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.smoothBCF_apply



set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open OAI.CubicEisenstein
open ActualEisensteinCubic ConcreteTraceCRT CubicJacobiGlobal
local notation "Eis" => ActualEisensteinCubic.O
namespace OAI.CubicEisenstein
theorem _root_.solution (p:Eis) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (n:ℕ) (h:Eis):
    cubicUnitGaussSum h (p^(n+1))=
      conductorFourier p (p^n) hp.ne_zero (pow_ne_zero _ hp.ne_zero)
        (fun x=>(primeCubicMulChar p hp hprimary^(n+1)) x) h:=by
  let χ:=primeCubicMulChar p hp hprimary
  let f:(Eis⧸Ideal.span {p*p^n})→ℂ:=fun x=>
    (χ^(n+1)) (conductorReduction p (p^n) x)*
      quotientTrace (p*p^n) (mul_ne_zero hp.ne_zero (pow_ne_zero _ hp.ne_zero))
        (Ideal.Quotient.mk _ h*x)
  have hsup:Function.support f⊆{x|IsUnit x}:=by
    intro x hx
    by_contra hn
    have hn':¬IsUnit (conductorReduction p (p^n) x):=
      fun hh=>hn ((conductorReduction_prime_power_unit p n x).mp hh)
    exact hx (by dsimp [f];rw [MulChar.map_nonunit _ hn',zero_mul])
  rw [pow_succ']
  change cubicUnitGaussSum h (p*p^n)=∑'x,f x
  rw [←tsum_subtype_eq_of_support_subset hsup]
  unfold cubicUnitGaussSum
  apply tsum_congr
  intro x
  let d:=GaussianShiftedPartition.representative (p*p^n) x.val
  have hd:Ideal.Quotient.mk (Ideal.span {p*p^n}) d=x.val:=
    GaussianShiftedPartition.representative_spec _ _
  change eisEmbedding (symbol d (p*p^n))*residueAdditive (3*h) (p*p^n) d=f x.val
  rw [←hd]
  dsimp [f]
  change _=(χ^(n+1)) (Ideal.Quotient.mk _ d)*_
  rw [MulChar.pow_apply' _ (Nat.succ_ne_zero n),primeCubicMulChar_mk,
    quotientTrace_mk_product,←pow_succ',cubicSymbol_pow_denominator,map_pow]
end OAI.CubicEisenstein
