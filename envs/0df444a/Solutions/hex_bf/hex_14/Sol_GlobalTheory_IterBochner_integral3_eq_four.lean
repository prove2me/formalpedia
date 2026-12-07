-- Prove2me | solution 1 for GlobalTheory.IterBochner.integral3_eq_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:08.225488+00:00
-- url     : https://prove2.me/submissions/550c5c6d-533d-494c-bb0e-8de57a57e74f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_8d.hex_78.Thm_GlobalTheory_IterBochner_ofReal_re_le
import Theorems.hex_12.hex_d3.Thm_GlobalTheory_IterBochner_ofReal_neg_re_le
import Theorems.hex_8a.hex_7f.Thm_GlobalTheory_IterBochner_ofReal_im_le
import Theorems.hex_05.hex_5d.Thm_GlobalTheory_IterBochner_ofReal_neg_im_le
import Theorems.hex_fb.hex_cd.Thm_GlobalTheory_IterBochner_integral_eq_four_of_ae
import Theorems.hex_46.hex_24.Thm_GlobalTheory_IterBochner_measurable_lintegral2
import Theorems.hex_1e.hex_bd.Thm_GlobalTheory_IterBochner_integral2_eq_four
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
theorem _root_.solution {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μX : Measure X)
    (μY : Measure Y) (μZ : Measure Z) [SFinite μY] [SFinite μZ] (q : X → Y → Z → ℂ)
    (hq : Measurable fun p : X × Y × Z => q p.1 p.2.1 p.2.2)
    (hfin : ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖q x y z‖ₑ ∂μZ ∂μY ∂μX < ⊤) :
    ∫ x, ∫ y, ∫ z, q x y z ∂μZ ∂μY ∂μX =
      (((∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (q x y z).re ∂μZ ∂μY ∂μX).toReal -
        (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q x y z).re) ∂μZ ∂μY ∂μX).toReal : ℝ) : ℂ) +
      (((∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (q x y z).im ∂μZ ∂μY ∂μX).toReal -
        (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q x y z).im) ∂μZ ∂μY ∂μX).toReal : ℝ) : ℂ) * Complex.I := by
  have hm : ∀ g : X × Y × Z → ENNReal, Measurable g → Measurable fun x => ∫⁻ y, ∫⁻ z, g (x, y, z) ∂μZ ∂μY :=
    fun g hg => measurable_lintegral2 μY μZ g hg
  have hc : Measurable fun p : X × Y × Z => (q p.1 p.2.1 p.2.2).re := Complex.measurable_re.comp hq
  have hd : Measurable fun p : X × Y × Z => (q p.1 p.2.1 p.2.2).im := Complex.measurable_im.comp hq
  have hN : Measurable fun x => ∫⁻ y, ∫⁻ z, ‖q x y z‖ₑ ∂μZ ∂μY := hm (fun p => ‖q p.1 p.2.1 p.2.2‖ₑ) hq.enorm
  refine integral_eq_four_of_ae μX (fun x => ∫ y, ∫ z, q x y z ∂μZ ∂μY) _ _ _ _ (fun x => ∫⁻ y, ∫⁻ z, ‖q x y z‖ₑ ∂μZ ∂μY)
    (hm (fun p => ENNReal.ofReal (q p.1 p.2.1 p.2.2).re) (ENNReal.measurable_ofReal.comp hc))
    (hm (fun p => ENNReal.ofReal (-(q p.1 p.2.1 p.2.2).re)) (ENNReal.measurable_ofReal.comp hc.neg))
    (hm (fun p => ENNReal.ofReal (q p.1 p.2.1 p.2.2).im) (ENNReal.measurable_ofReal.comp hd))
    (hm (fun p => ENNReal.ofReal (-(q p.1 p.2.1 p.2.2).im)) (ENNReal.measurable_ofReal.comp hd.neg))
    (fun x => lintegral_mono fun y => lintegral_mono fun z => ofReal_re_le _)
    (fun x => lintegral_mono fun y => lintegral_mono fun z => ofReal_neg_re_le _)
    (fun x => lintegral_mono fun y => lintegral_mono fun z => ofReal_im_le _)
    (fun x => lintegral_mono fun y => lintegral_mono fun z => ofReal_neg_im_le _) hfin ?_
  filter_upwards [ae_lt_top hN hfin.ne] with x hx
  exact integral2_eq_four μY μZ (q x) (hq.comp measurable_prodMk_left) hx
end GlobalTheory.IterBochner
