-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.raw_symbol_order_other_planes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:05.941209+00:00
-- url     : https://prove2.me/submissions/46d98895-a949-404c-9b4e-99b34e21ecb5

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul
import Theorems.hex_39.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_Cpow
import Theorems.hex_18.hex_e3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_pow
import Theorems.hex_5e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_pow
import Theorems.hex_8d.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0
import Theorems.hex_40.hex_66.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_C_alt
import Theorems.hex_fb.hex_0e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_integral
import Theorems.hex_91.hex_07.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_true_coordinates_integral
import Theorems.hex_63.hex_65.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_determinant_integral
import Theorems.hex_b5.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_top_product_determinant_integral
import Theorems.hex_24.hex_8e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_orderGe_iff_inWPow_subst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O]
    [Algebra (WF p n') O] (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (Q : ℕ)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (c' mu la : ℕ) (τ : Term n' k O)
    (hτ : τ.Valid p n' w n' r Q g) {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg' : IsGLW g')
    (eR : InWj w (subst p n' O w n' r g' (Rloc p n' O Fr g)) 1) :
    InWj w (subst p n' O w n' r g' (τ.raw p n' w Fr hrk g c' mu la)) (τ.level + c') := by
  have hk : ∀ l, InWj w (subst p n' O w n' r g' (τ.ka l)) (τ.o l) := fun l =>
    (orderGe_iff_inWPow_subst w g' _ _).1 ((hτ.1 l).2.2.2.2.2 g' hg')
  have e1 : InWj w (subst p n' O w n' r g' (C (algebraMap O (KK O) (w ^ τ.i)) * ∏ l, τ.ka l))
      (τ.i + ∑ l, τ.o l) := by
    rw [map_mul, map_prod, subst_C_alt]
    exact inWj_mul (inWj_Cpow _) (inWj_prod Finset.univ _ _ (fun l _ => hk l))
  have e2 : InWj w (subst p n' O w n' r g' (Rloc p n' O Fr g ^ c')) (c' * 1) := by
    rw [map_pow]; exact inWj_pow eR c'
  have e3 : InWj w (subst p n' O w n' r g' (∏ j ∈ Finset.range Fr.J, (Del p n' O Fr g j) ^ la)) 0 :=
    subst_integral w r hg' (inWj_prod0 _ _ fun j _ => inWPow_zero_pow (frame_determinant_integral Fr w g j) la)
  have e4 := subst_integral w r hg' (top_product_determinant_integral Fr w hrk g mu)
  have e5 := subst_integral w r hg' (true_coordinates_integral w hg τ.h)
  have hl : τ.level + c' = τ.i + ∑ l, τ.o l + c' * 1 + 0 + 0 + 0 := by simp [Term.level]
  rw [hl]
  unfold Term.raw
  rw [map_mul, map_mul, map_mul, map_mul]
  exact inWj_mul (inWj_mul (inWj_mul (inWj_mul e1 e2) e3) e4) e5
end Formalism.MainNotions.G.WittFrameLocaliserOrders
