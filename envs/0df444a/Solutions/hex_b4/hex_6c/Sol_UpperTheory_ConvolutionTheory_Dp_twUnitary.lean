-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.twUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:01:02.666398+00:00
-- url     : https://prove2.me/submissions/41f9fb98-4ade-4e85-916b-1cc75bd90936

import Definitions.hex_f4.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_90.hex_53.Thm_UpperTheory_ConvolutionTheory_C_twistUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.Dp.TwUnitary := by
  intro K _ _ n μ _ θ
  obtain ⟨U, hU, hint, -⟩ := UpperTheory.ConvolutionTheory.C.twistUnitary K n μ θ
  have h : ∀ v, θ.U v = U v := fun v => by rw [← hU]; rfl
  refine ⟨fun v => ?_, fun w => ?_, fun g v => ?_⟩
  · rw [h]; exact U.norm_map v
  · obtain ⟨v, hv⟩ := U.surjective w
    exact ⟨v, (h v).trans hv⟩
  · rw [h, h]; exact hint g v
end UpperTheory.ConvolutionTheory.Dp
