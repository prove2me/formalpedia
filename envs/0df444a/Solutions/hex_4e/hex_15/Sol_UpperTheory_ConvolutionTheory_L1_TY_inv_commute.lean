-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.TY.inv_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T02:49:37.034485+00:00
-- url     : https://prove2.me/submissions/09b53c68-078d-4d24-93ed-965f490b9f44

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
import Theorems.hex_b6.hex_01.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_mem
import Theorems.hex_a2.hex_40.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_inner
import Theorems.hex_34.hex_85.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_eq_of
import Theorems.hex_20.hex_07.Thm_Formalism_HN_PlaceDecomposition_prj_mem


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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
namespace UpperTheory.ConvolutionTheory.L1.TY
theorem _root_.solution (π : UnitaryRep Γ H) {V : Submodule ℂ H} (hV : IsClosed (V : Set H)) (hi : π.IsInvariant V) (g : Γ) (v : H) :
    prj V (π g v) = π g (prj V v) := by
  refine prj_eq_of hV _ _ (hi _ _ (prj_mem hV v)) fun w hw => ?_
  have h1 : w = π g (π g⁻¹ w) := by rw [← UnitaryRep.map_mul_apply, mul_inv_cancel, UnitaryRep.map_one_apply]
  rw [← map_sub, h1, UnitaryRep.inner_map_map]
  exact prj_inner v (hi _ _ hw)
end UpperTheory.ConvolutionTheory.L1.TY
