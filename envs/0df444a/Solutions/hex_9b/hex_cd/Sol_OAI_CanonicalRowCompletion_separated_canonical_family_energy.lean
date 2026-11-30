-- Prove2me | solution 1 for OAI.CanonicalRowCompletion.separated_canonical_family_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T13:10:42.33703+00:00
-- url     : https://prove2.me/submissions/2bede29f-3c54-422a-b9a4-6cafcab5bd1a

import Definitions.hex_4d.hex_25.Def_OAI_NumberTheory_DirichletL_Eisenstein_CoordinateLaplacian
import Definitions.hex_5d.hex_04.Def_OAI_NumberTheory_DirichletL_CubicSieve_DensityBudgets
import Theorems.hex_08.hex_37.Thm_OAI_CanonicalRowCompletion_rowFamilyEnergy_integral_polynomial
import Theorems.hex_e9.hex_f8.Thm_OAI_CanonicalRowCompletion_rowFamilyEnergy_const_mul
import Theorems.hex_75.hex_af.Thm_OAI_CanonicalRowCompletion_separated_canonical_integrable
import Theorems.hex_71.hex_14.Thm_OAI_ActualEisensteinCubic_principalSexticRow_mk
import Theorems.hex_c6.hex_26.Thm_OAI_CanonicalCubeSeparation_cubeFrequencyFactor_norm
import Theorems.hex_56.hex_a3.Thm_OAI_CanonicalCubeSeparation_sourceLogProfile_apply
import Theorems.hex_58.hex_ec.Thm_OAI_CanonicalRowCompletion_cubeIndex_apply
import Theorems.hex_6f.hex_4f.Thm_OAI_CubicEisenstein_finiteCubicMultiplier_coe
import Theorems.hex_ea.hex_e6.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_apply
import Theorems.hex_49.hex_13.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_source
import Theorems.hex_43.hex_40.Thm_OAI_CubicEisenstein_integralComplexMatrix_apply
import Theorems.hex_17.hex_a3.Thm_OAI_CubicEisenstein_kernelLocalLift_symm
import Theorems.hex_ef.hex_54.Thm_OAI_CubicEisenstein_kernelQuotientChart_symm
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
import Theorems.hex_e5.hex_86.Thm_OAI_IdealGaussCRT_quotientProdEquivPi_mk
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_a4.hex_ad.Thm_OAI_InitialMeanSquare_initialLogProfile_apply
import Theorems.hex_7e.hex_77.Thm_OAI_JointLogSeparation_frequencyTwist_apply
import Theorems.hex_25.hex_53.Thm_OAI_JointLogSeparation_frequencyTwist_norm
import Theorems.hex_05.hex_e5.Thm_OAI_JointLogSeparation_frequencyTwist_twice
import Theorems.hex_61.hex_4c.Thm_OAI_JointLogSeparation_weighted_schwartz_integrable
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
import Theorems.hex_df.hex_56.Thm_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_L2Compactness_smoothBCF_apply
attribute [local simp] OAI.ActualEisensteinCubic.principalSexticRow_mk
attribute [local simp] OAI.CanonicalCubeSeparation.cubeFrequencyFactor_norm
attribute [local simp] OAI.CanonicalCubeSeparation.sourceLogProfile_apply
attribute [local simp] OAI.CanonicalRowCompletion.cubeIndex_apply
attribute [local simp] OAI.CubicEisenstein.finiteCubicMultiplier_coe
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_apply
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_source
attribute [local simp] OAI.CubicEisenstein.integralComplexMatrix_apply
attribute [local simp] OAI.CubicEisenstein.kernelLocalLift_symm
attribute [local simp] OAI.CubicEisenstein.kernelQuotientChart_symm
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
open MeasureTheory
open scoped BigOperators Classical
open OAI.CanonicalRowCompletion
open MeasureTheory
open scoped BigOperators Classical SchwartzMap
open ActualEisensteinCubic
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O columnWeight
open SecondPassArithmetic hiding O
open FirstPassCubeLabels hiding O
open CanonicalCubeSeparation JointLogSeparation
variable {ι : Type*} [DecidableEq ι]
  (p : ι → ActualEisensteinCubic.O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, lambda ∉ Ideal.span {p i})
namespace OAI.CanonicalRowCompletion
theorem _root_.solution
    (pool : Finset ι) (Q : Finset (ι →₀ ℕ)) (labels : Finset (Ideal ActualEisensteinCubic.O))
    (β : Ideal ActualEisensteinCubic.O → (ι →₀ ℕ) → ℂ) (n : (ι →₀ ℕ) → ℝ)
    (Ψ : ActualEisensteinCubic.O →* ℂ) (m : ActualEisensteinCubic.O) (b V : 𝓢(ℝ,ℂ))
    (B ell K E : ℝ) (d : ℕ) (hB : 0 < B) (hell : 0 < ell) (hK : 0 < K) (hE : 0 ≤ E)
    (hbound : ∀ ξ : ℝ,
      rowFamilyEnergy labels (fun I z =>
        reopenedCanonicalRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
          Ψ m (idealGenerator I) (fun T => frequencyTwist V ξ (columnLog p ell T)) z) K ≤
        E*(1+|ξ|)^(2*d)) :
    rowFamilyEnergy labels (fun I z => ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, b ξ *
        reopenedCanonicalRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
          Ψ m (idealGenerator I) (fun T => frequencyTwist V ξ (columnLog p ell T)) z) K ≤
      (B^2*ell)⁻¹ * E*(∫ ξ : ℝ, ‖b ξ‖*(1+|ξ|)^d)^2 := by
  have hb : Integrable (fun ξ : ℝ => ‖b ξ‖*(1+|ξ|)^d) := by
    simpa only [Real.norm_eq_abs,mul_comm] using weighted_schwartz_integrable b d
  have hφ (I : Ideal ActualEisensteinCubic.O) (z : ActualEisensteinCubic.O) : Integrable (fun ξ : ℝ => b ξ *
      reopenedCanonicalRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
        Ψ m (idealGenerator I) (fun T => frequencyTwist V ξ (columnLog p ell T)) z) :=
    separated_canonical_integrable p hp hcop hg pool Q (β I) n Ψ m (idealGenerator I) z b V B ell
  have hm := rowFamilyEnergy_integral_polynomial labels K hK b
    (fun I z ξ => reopenedCanonicalRow p hp hcop hg pool Q (separatedCubeCoefficient (β I) n B ξ)
      Ψ m (idealGenerator I) (fun T => frequencyTwist V ξ (columnLog p ell T)) z)
    d E hE hb hφ hbound
  have hn : ‖((B*Real.sqrt ell : ℝ) : ℂ)⁻¹‖^2 = (B^2*ell)⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB (Real.sqrt_pos.mpr hell)),inv_pow,mul_pow,Real.sq_sqrt hell.le]
  rw [rowFamilyEnergy_const_mul labels _ K hK, hn]
  convert mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (B^2*ell)⁻¹) using 1 <;> first | rfl | ring
end OAI.CanonicalRowCompletion
