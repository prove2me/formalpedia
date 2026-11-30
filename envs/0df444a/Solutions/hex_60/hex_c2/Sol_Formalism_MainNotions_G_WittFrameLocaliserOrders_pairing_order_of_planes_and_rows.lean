-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_order_of_planes_and_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:31.723729+00:00
-- url     : https://prove2.me/submissions/de6a55f6-780b-4a8a-ac54-139fe5cb7987

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_05.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_adjugate_mem_subalgebra
import Theorems.hex_13.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_position_of_nat
import Theorems.hex_b1.hex_93.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_uniformiser_power_leading_mem_order
import Theorems.hex_c6.hex_68.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_even_index
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_odd_index
import Theorems.hex_08.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_top_determinant
import Theorems.hex_df.hex_73.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_key_integral
import Theorems.hex_57.hex_db.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_third_key_integral
import Theorems.hex_a4.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_one_of_C_w_mul
import Theorems.hex_d4.hex_3d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_minor_tail_mem_order_two
import Theorems.hex_9a.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_pairing_key_leading_part
import Theorems.hex_9e.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inT_of_mem_supported
import Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
import Theorems.hex_9d.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pairing_matrix_supported_tops
import Theorems.hex_55.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_row_power_supported_on_tops
import Theorems.hex_99.hex_9f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_key_supported_on_tops
import Theorems.hex_40.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pairingKey_on_tops
import Theorems.hex_ad.hex_f6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_key_leading_supported_on_tops
import Theorems.hex_fd.hex_19.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_third_key_leading_supported_on_tops
import Theorems.hex_75.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_minor_leading_part_normal_degree
import Theorems.hex_d4.hex_27.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_k3_leading_support_normDeg_eq_one
import Theorems.hex_c2.hex_b1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_unit_conjugation_identity
import Theorems.hex_9c.hex_2f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mul_eq_of_mul_eq_one_cancel
import Theorems.hex_ec.hex_2d.Thm_Formalism_CountingSumsFrames_Top_detMulEqSumAdjugate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : RowsPairOnPlanes) (h2 : RowsEvenTopsInWindow) : PointsLemma D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV Q hQ g hg s hs b hb
  have hn : Even n' := hH.2.2.2.2
  have hrk : r ≤ k := hH.2.2.1
  have hp : 2 ≤ p := by have := hH.1; omega
  have hA : RowsEvenTopsBefore Fr (s.val : ℤ) := h2 n' r Fr L₁ N₁ hV hn (by have := hH.2.1; omega) (s.val : ℤ)
  have hQ1 : 1 ≤ 2 * Q := by
    have h3 : 1 ≤ Qj Fr p 0 := Nat.one_le_pow _ _ (by omega)
    have h4 := hQ.1 0
    omega
  have hw : algebraMap O (KK O) S.w ≠ 0 := by
    intro h
    exact S.w_irr.ne_zero ((IsFractionRing.injective O (KK O)) (by rw [h, map_zero]))
  have hab : (C (wInv S.w) * C (algebraMap O (KK O) S.w) : MvPolynomial (TV n' k) (KK O)) = 1 := by
    rw [← C_mul, wInv, inv_mul_cancel₀ hw, C_1]
  have hsT : posOf n' (s.val : ℤ) ∈ Fr.TT := by rw [residue_position_of_nat]; exact hs
  by_cases hE : Even s.val
  · have hc : r ≤ b.val := (normal_variable_iff_even_index hE b).mp hb
    have hEz : Even (s.val : ℤ) := (Int.even_coe_nat _).mpr hE
    refine ⟨1, fun _ => firstKeyMinor p O Fr hrk g (s.val : ℤ) b, fun _ => firstKeyLeading p S.w Fr hrk (s.val : ℤ) b,
      fun _ => (-1) ^ r, fun _ => ⟨⟨first_key_integral Fr hrk g _ b, hQ1, minor_leading_part_normal_degree S.w Fr hrk hn _ hEz hA b hc,
        inWPow_one_of_C_w_mul S.w _, minor_tail_mem_order_two hp S.w Fr hrk hg hn _ hEz hA b hc,
        fun g' hg' => (h1 p n' r k O S hO hH Fr L₁ N₁ hV g g' hg hg' s hs).1 hE b hc⟩,
        inT_of_mem_supported (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _),
        first_key_supported_on_tops Fr hrk g _ hsT hA b, first_key_leading_supported_on_tops S.w Fr hrk _ hsT hA b,
        onTops_of_supported Fr (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)⟩, ?_⟩
    rw [subst_top_determinant S.w Fr hrk hg hn _ hA, Fin.sum_univ_one]
    unfold firstKeyLeading
    rw [residue_position_of_nat, map_mul, map_mul, MvPolynomial.map_X]
    refine unit_conjugation_identity _ _ _ _ _ hab ?_
    rw [← map_mul, ← mul_pow]
    simp
  · have hc : b.val < r := (normal_variable_iff_odd_index hE b).mp hb
    have hEz : ¬ Even (s.val : ℤ) := fun h => hE ((Int.even_coe_nat _).mp h)
    refine ⟨r, fun l => pairingKey p O Fr g (s.val : ℤ) l, fun l => pairingKeyLeadingPart p S.w Fr hrk (s.val : ℤ) l,
      fun l => (topPairingMatrix p O Fr hrk (s.val : ℤ)).adjugate ⟨b.val, hc⟩ l,
      fun l => ⟨⟨third_key_integral Fr hg _ l, hQ1, k3_leading_support_normDeg_eq_one S.w Fr hrk hn _ hEz hA l,
        inWPow_one_of_C_w_mul S.w _, ?_,
        fun g' hg' => (h1 p n' r k O S hO hH Fr L₁ N₁ hV g g' hg hg' s hs).2 hE l⟩,
        inT_of_mem_supported (adjugate_mem_subalgebra _ _ (pairing_matrix_supported_tops Fr hrk hn _ hA) _ _),
        pairingKey_on_tops Fr g _ hsT hA l, third_key_leading_supported_on_tops S.w Fr hrk _ hsT hA l,
        onTops_of_supported Fr (adjugate_mem_subalgebra _ _ (row_power_supported_on_tops Fr hrk _ hA) _ _)⟩, ?_⟩
    · rw [substitute_pairing_key_leading_part hp S.w Fr hrk hg hn _ hEz hA l, add_sub_cancel_left]
      exact uniformiser_power_leading_mem_order S.w 2 _
    · have e := congrArg (MvPolynomial.map (algebraMap O (KK O)))
        (Formalism.CountingSumsFrames.Top.detMulEqSumAdjugate (MvPolynomial (TV n' k) O) r (topPairingMatrix p O Fr hrk (s.val : ℤ))
          (fun a : Fin r => X (posOf n' (s.val : ℤ), Fin.castLE hrk a)) ⟨b.val, hc⟩)
      beta_reduce at e
      rw [map_mul, map_sum, MvPolynomial.map_X] at e
      have hX : (X (s, b) : MvPolynomial (TV n' k) (KK O)) =
          X (posOf n' (s.val : ℤ), Fin.castLE hrk ⟨b.val, hc⟩) := by
        rw [residue_position_of_nat]; rfl
      rw [subst_top_determinant S.w Fr hrk hg hn _ hA, hX, mul_comm]
      refine e.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_mul]
      unfold pairingKeyLeadingPart
      exact mul_eq_of_mul_eq_one_cancel _ _ _ _ hab
end Formalism.MainNotions.G.WittFrameLocaliserOrders
