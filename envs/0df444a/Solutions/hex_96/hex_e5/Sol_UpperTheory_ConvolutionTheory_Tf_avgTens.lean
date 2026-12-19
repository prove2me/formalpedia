-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.avgTens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:42:38.493743+00:00
-- url     : https://prove2.me/submissions/5f4956ec-f97b-4857-8d3a-6e1b698e149d

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_bf.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_IsNormAlong
import Definitions.hex_6b.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AvgTens
import Theorems.hex_bf.hex_03.Thm_GroundTheory_Automorphic_CuspidalSpectrum_zInf_mul_comm
import Theorems.hex_73.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_tensApply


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
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (β : TI K n) (e : TF K n) (Φ : AdelicGLn.AdelicGL K n → ℂ),
      (∀ g, Φ g = β (infPart K n g) * e (finPart K n g)) →
      (∀ x, PositivityTheory.Rg.Tf.Geo.avg Φ x = tens β e x) ∧
      ∀ g : AdelicGLn.AdelicGL K n, archEquiv K n (PositivityTheory.Rg.Tf.Geo.mapGL n (RingHom.fst _ _) g) = infPart K n g := by
  intro K _ _ n hn β e Φ hΦ
  refine ⟨fun x => ?_, fun g => ?_⟩
  · have hemb : MeasurableEmbedding GroundTheory.Global.expPos :=
      GroundTheory.Global.expPosHomeomorph.measurableEmbedding
    rw [(UpperTheory.ConvolutionTheory.Tf.tensApply K n hn β e).1 x, tensFun, kbar, GroundTheory.Global.posRealMeasure_eq_map_expPos,
      hemb.integral_map, ← integral_mul_const]
    unfold PositivityTheory.Rg.Tf.Geo.avg
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h1 : infPart K n (centralSection K n (GroundTheory.Global.expPos t) * (x : AdelicGLn.AdelicGL K n)) =
        infPart K n (x : AdelicGLn.AdelicGL K n) * zInf K n (GroundTheory.Global.expPos t) := by
      rw [map_mul (infPart K n), ← zInf_mul_comm]
      rfl
    have h2 : CuspidalSpectrum.finPart K n (centralSection K n (GroundTheory.Global.expPos t) * (x : AdelicGLn.AdelicGL K n)) =
        CuspidalSpectrum.finPart K n (x : AdelicGLn.AdelicGL K n) := by
      rw [map_mul (CuspidalSpectrum.finPart K n), finPart_centralSection, one_mul]
    change Φ (centralSection K n (GroundTheory.Global.expPos t) * (x : AdelicGLn.AdelicGL K n)) = _
    rw [hΦ, h1, h2]
  · rw [infPart_apply]
    rfl
end UpperTheory.ConvolutionTheory.Tf
