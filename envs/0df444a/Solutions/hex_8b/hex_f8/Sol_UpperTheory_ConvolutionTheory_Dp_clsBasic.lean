-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Dp.clsBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:57:50.022125+00:00
-- url     : https://prove2.me/submissions/c87dd754-fd01-4244-8f08-57f42185a255

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_41.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClsBasic
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_9f.Thm_GlobalTheory_Doubling_IsKFinite_translate
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_Grow_ModGrowthExp_translate
import Theorems.hex_58.hex_40.Thm_GlobalTheory_Grow_ModGrowth_translate
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
import Theorems.hex_ff.hex_d2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_ae_eq_quotFun
import Theorems.hex_2e.hex_a9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_translate
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne
import Theorems.hex_02.hex_cb.Thm_GroundTheory_Automorphic_CuspidalSpectrum_toLp_injective
import Theorems.hex_8a.hex_3f.Thm_GroundTheory_Automorphic_MultiplicityOne_HasContRep_translate
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
    UpperTheory.ConvolutionTheory.Dp.ClsBasic := by
  intro K _ _ n μ _
  have hr : ∀ φ : cuspForms K n, IsContRep μ (clsL μ φ)
      (fun y => (φ : AdelicGLn.AdelicGL K n → ℂ) (y : AdelicGLn.AdelicGL K n)) := fun φ => isContRep_cuspToL2 μ φ
  refine ⟨fun φ hφ h => eq_zero_of_cuspVecL_eq_zero hφ (toLp_injective μ (h.trans (map_zero (toLp μ)).symm)),
    fun φ => (cuspToL2 μ φ).2, fun φ hφ ψ g h => ?_, fun φ _ => ?_⟩
  · have h1 := (hr φ).translate (retractOne g)
    have e : (fun y : normOneGL K n => (φ : AdelicGLn.AdelicGL K n → ℂ) ((y * retractOne g : normOneGL K n) : AdelicGLn.AdelicGL K n)) =
        fun y : normOneGL K n => (ψ : AdelicGLn.AdelicGL K n → ℂ) (y : AdelicGLn.AdelicGL K n) := funext fun y => by
      have e1 : g = (retractOne g : AdelicGLn.AdelicGL K n) * centralSection K n (detModule K n g) := by
        rw [coe_retractOne, inv_mul_cancel_right]
      rw [h]
      conv_rhs => rw [e1, ← mul_assoc, apply_mul_centralSection_of_mem hφ]
      rfl
    have h2 : IsContRep μ (RG μ g (clsL μ φ)) fun y : normOneGL K n => (ψ : AdelicGLn.AdelicGL K n → ℂ) (y : AdelicGLn.AdelicGL K n) := by
      rw [← e]
      exact h1
    exact Lp.ext ((hr ψ).ae_eq_quotFun.trans h2.ae_eq_quotFun.symm)
  · refine (hr φ).ae_eq_quotFun.trans (Filter.Eventually.of_forall fun y => ?_)
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
end UpperTheory.ConvolutionTheory.Dp
