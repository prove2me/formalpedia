-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.TY.operatorAt_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:45:22.976071+00:00
-- url     : https://prove2.me/submissions/63a64440-78cf-4362-9be1-030e36127134

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_bd.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_comp_integrated_of_mem_intertwiners
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
namespace UpperTheory.ConvolutionTheory.L1.TY
theorem _root_.solution {s s' : archGroup F n →* archGroup E n} (hs : Continuous s) (hs' : Continuous s')
    (ν : Measure (archGroup F n)) [ν.IsHaarMeasure] (a : TI F n) (T : LL μ →L[ℂ] LL μ)
    (h : ∀ x u, T (rightRegularRep (rationalGLOne E n) μ (archP E n (s x)) u) =
      rightRegularRep (rationalGLOne E n) μ (archP E n (s' x)) (T u)) (v : LL μ) :
    T (OComponent μ s hs ν a v) = OComponent μ s' hs' ν a (T v) := by
  have key : T ∘L OComponent μ s hs ν a = OComponent μ s' hs' ν a ∘L T := by
    refine UnitaryRep.comp_integrated_of_mem_intertwiners _ _ ?_ _
    intro x u
    exact h x u
  exact DFunLike.congr_fun key v
end UpperTheory.ConvolutionTheory.L1.TY
