-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.rrTens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:43:53.919701+00:00
-- url     : https://prove2.me/submissions/35e30444-275f-408b-9b34-b8f8f41500ab

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_4d.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommInt
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_40.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RrTens
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_ec.hex_42.Thm_GroundTheory_Automorphic_CuspidalSpectrum_inner_integrated_ccToL1_eq
import Theorems.hex_97.hex_7f.Thm_GroundTheory_Automorphic_MultiplicityOne_continuous_finProj
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_de.hex_40.Thm_UpperTheory_ConvolutionTheory_Tf_commInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], Compat μ ν m →
      ∀ (β : TI K n) (e : TF K n), RR μ (tens β e) = Oinf μ ν β ∘L Ofin μ m e := by
  intro K _ _ n hn μ _ ν _ m _ hC β e
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  have h1 := inner_integrated_ccToL1_eq (rightRegularRep (rationalGLOne K n) μ) μ (tens β e) w v
  have h2 := (UpperTheory.ConvolutionTheory.Tf.commInt (normOneGL K n) (archGroup K n) (AdelicGLn.FiniteAdelicGL K n) (LL μ)
    (rightRegularRep (rationalGLOne K n) μ) (archP K n) continuous_archP (MultiplicityOne.finProj K n)
    MultiplicityOne.continuous_finProj ν m β e).1 w v
  have h3 := hC β e (fun g => ⟪w, rightRegularRep (rationalGLOne K n) μ g v⟫_ℂ)
    (continuous_const.inner ((rightRegularRep (rationalGLOne K n) μ).continuous_orbit v))
  exact h1.trans (h3.trans h2.symm)
end UpperTheory.ConvolutionTheory.Tf
