-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.TY.GA_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T02:54:44.070553+00:00
-- url     : https://prove2.me/submissions/7937d1ca-c183-4764-b798-7d74dc7840cc

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
import Theorems.hex_9e.hex_e9.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_commute
import Theorems.hex_ab.hex_2e.Thm_UpperTheory_ConvolutionTheory_L1_TY_rhoL_adj
import Theorems.hex_9a.hex_bd.Thm_UpperTheory_ConvolutionTheory_L1_TY_mem_GA
import Theorems.hex_b7.hex_86.Thm_UpperTheory_ConvolutionTheory_L1_TY_GA_closed
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate InnerProductSpace Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.L1.TY
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {J : ∀ w : Pl K, Subgroup (Gw n w)} {χ : ∀ w : Pl K, Gw n w → ℂ}
namespace UpperTheory.ConvolutionTheory.L1.TY
theorem _root_.solution {A : Set (Pl K)} (B : LL μ →L[ℂ] LL μ) (hB : ∀ u ∈ A, ∀ x, Commute B (rhoL μ u x)) :
    Commute B (prj (GA μ J χ A)) := by
  have key : ∀ B : LL μ →L[ℂ] LL μ, (∀ u ∈ A, ∀ x, Commute B (rhoL μ u x)) → ∀ v ∈ GA μ J χ A, B v ∈ GA μ J χ A :=
    fun B hB v hv => (mem_GA μ).2 fun u hu y hy => by
      rw [← ContinuousLinearMap.mul_apply, ← (hB u hu y).eq, ContinuousLinearMap.mul_apply, (mem_GA μ).1 hv u hu y hy, map_smul]
  refine prj_commute (GA_closed μ A) B (key B hB) (key _ fun u hu x => ?_)
  have h := (hB u hu x⁻¹).star_star
  rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, rhoL_adj, inv_inv] at h
end UpperTheory.ConvolutionTheory.L1.TY
