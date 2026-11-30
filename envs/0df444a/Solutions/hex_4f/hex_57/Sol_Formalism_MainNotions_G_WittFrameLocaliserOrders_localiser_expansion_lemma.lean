-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_expansion_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:35.641142+00:00
-- url     : https://prove2.me/submissions/6425135d-7b61-4d90-908d-26e6eb1ad51c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1b.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_card_complement_index_set
import Theorems.hex_ed.hex_ec.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_neg
import Theorems.hex_c4.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_pow
import Theorems.hex_ac.hex_96.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_prod
import Theorems.hex_94.hex_0d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_two_le_frame_exponent
import Theorems.hex_0a.hex_eb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_complement_minor_order_pos
import Theorems.hex_36.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_determinant_powers_lift_into_terms
import Theorems.hex_c5.hex_82.Thm_Formalism_CountingSumsFrames_Top_locExpand
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Conclusion2 D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV g hg
  obtain ⟨hp13, hr2, hrk, hn2, hnE⟩ := hH
  have hJ : 1 ≤ Fr.J := hV.1
  have hexp := Formalism.CountingSumsFrames.Top.locExpand (MvPolynomial (TV n' k) (KK O)) (↥(II r k)) Fr.J
    (fun j => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
    (fun I j => subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I.1)) (fun j => Qj Fr p (j : ℤ)) hJ
  have hcard : Fintype.card (↥(II r k)) = r * (k - r) := by
    rw [Fintype.card_coe]; exact card_complement_index_set hrk (by omega)
  have halpha : ∀ j : ℕ, alpha p Fr k (j : ℤ) =
      (if j = 0 then 1 else 0) + Fintype.card (↥(II r k)) * (Qj Fr p (j : ℤ) - 1) := by
    intro j
    rw [hcard]
    simp [alpha]
  have hR : subst p n' O S.w n' r g (Rloc p n' O Fr g) =
      subst p n' O S.w n' r g (Del p n' O Fr g ((0 : ℕ) : ℤ)) * ∏ I : ↥(II r k),
        (∏ j ∈ Finset.range Fr.J, subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)) ^ (Qj Fr p (j : ℤ) - 1) -
          ∏ j ∈ Finset.range Fr.J, subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I.1) ^ (Qj Fr p (j : ℤ) - 1)) := by
    rw [Finset.prod_coe_sort (II r k) (fun I =>
        (∏ j ∈ Finset.range Fr.J, subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)) ^ (Qj Fr p (j : ℤ) - 1) -
          ∏ j ∈ Finset.range Fr.J, subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I) ^ (Qj Fr p (j : ℤ) - 1)))]
    simp only [Rloc, map_mul, map_prod, map_sub, map_pow, Nat.cast_zero]
  have hR0 : subst p n' O S.w n' r g (R0 p n' O Fr g) =
      (fun T : Finset (↥(II r k)) => (-1) ^ T.card *
        (∏ j ∈ Finset.range Fr.J, subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)) ^
          ((if j = 0 then 1 else 0) + Fintype.card (↥(II r k)) * (Qj Fr p (j : ℤ) - 1) - T.card * (Qj Fr p (j : ℤ) - 1))) *
          ∏ I ∈ T, ∏ j ∈ Finset.range Fr.J,
            subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I.1) ^ (Qj Fr p (j : ℤ) - 1)) ∅ := by
    simp only [R0, map_prod, map_pow, Finset.card_empty, pow_zero, one_mul, zero_mul, Nat.sub_zero,
      Finset.prod_empty, mul_one, halpha]
  have hmem : subst p n' O S.w n' r g (Rloc p n' O Fr g - R0 p n' O Fr g) ∈
      AddSubmonoid.closure (lemmaOneTerms p S.w Fr (fun j => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))) := by
    rw [map_sub, hR, hexp, hR0, ← Finset.sum_erase_eq_sub (Finset.mem_univ ∅)]
    refine sum_mem fun T hT => ?_
    have hTne : T ≠ ∅ := (Finset.mem_erase.1 hT).1
    have hTc : 1 ≤ T.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hTne)
    have hW : (-1) ^ T.card * ∏ I ∈ T, ∏ j ∈ Finset.range Fr.J,
        subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I.1) ^ (Qj Fr p (j : ℤ) - 1) ∈
        uniformiserOrderFiltration (k := k) S.w Fr (∑ _I ∈ T, ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) * 1) := by
      have h0 : ∏ I ∈ T, ∏ j ∈ Finset.range Fr.J,
          subst p n' O S.w n' r g (minorI p n' O Fr g (j : ℤ) I.1) ^ (Qj Fr p (j : ℤ) - 1) ∈
          uniformiserOrderFiltration (k := k) S.w Fr (∑ _I ∈ T, ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) * 1) :=
        order_filtration_prod S.w Fr T _ _ fun I _ => order_filtration_prod S.w Fr _ _ _ fun j _ =>
          order_filtration_pow S.w Fr (complement_minor_order_pos S.w hV hnE (by omega) hg (j : ℤ) I.2) _
      rcases neg_one_pow_eq_or (MvPolynomial (TV n' k) (KK O)) T.card with h | h
      · rw [h, one_mul]; exact h0
      · rw [h, neg_one_mul]; exact order_filtration_neg S.w Fr h0
    have hEq : ∑ _I ∈ T, ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) * 1 =
        T.card * ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) := by
      simp [Finset.sum_const]
    have hge : ∀ j < Fr.J, T.card * (Qj Fr p (j : ℤ) - 1) ≤
        ∑ _I ∈ T, ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) * 1 := by
      intro j hj
      rw [hEq]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun j : ℕ => Qj Fr p (j : ℤ) - 1)
        (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hj))
    have hl := determinant_powers_lift_into_terms (p := p) S.w (fun j => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ)))
      (∑ _I ∈ T, ∑ j ∈ Finset.range Fr.J, (Qj Fr p (j : ℤ) - 1) * 1)
      (fun j => (if j = 0 then 1 else 0) + Fintype.card (↥(II r k)) * (Qj Fr p (j : ℤ) - 1) -
        T.card * (Qj Fr p (j : ℤ) - 1)) ?_ ?_ hW
    · convert hl using 1
      ring
    · have h0 := hge 0 (by omega)
      have hq := two_le_frame_exponent hV (by omega : 1 ≤ r) (by omega : 2 ≤ p) ((0 : ℕ) : ℤ)
      have : 1 ≤ T.card * (Qj Fr p ((0 : ℕ) : ℤ) - 1) := Nat.mul_pos hTc (by omega)
      omega
    · intro j hj
      have h0 := hge j hj
      rw [halpha j]
      omega
  obtain ⟨l, hl, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure hmem
  have h' : ∀ i : Fin l.length, l[i.1] ∈
      lemmaOneTerms p S.w Fr (fun j => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ))) :=
    fun i => hl _ (List.getElem_mem i.2)
  choose e ex nu H hc using h'
  refine ⟨l.length, e, ex, nu, H, fun i => (hc i).1, ?_⟩
  rw [← hsum, ← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun i _ => (hc i).2
end Formalism.MainNotions.G.WittFrameLocaliserOrders
