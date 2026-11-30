-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.explicit_map_onto_two_letter_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:13.383978+00:00
-- url     : https://prove2.me/submissions/b3d3ac6a-63d9-4e51-b2c5-32d7e6387dca

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
import Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_flipOneThree_Pf_Psi_xs
import Theorems.hex_35.hex_6a.Thm_Formalism_MainNotions_flipOneThree_Pf_Psi_ys
import Theorems.hex_a3.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_isHom_prodX
import Theorems.hex_ae.hex_6c.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_monomial_split
import Theorems.hex_f6.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_mul_mem_PolAB
import Theorems.hex_c9.hex_47.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_nuOf_vec
import Theorems.hex_a9.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_nuOf_cov
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_b7.Thm_Formalism_MainNotions_flipOneThree_Pf_ShapeCovering_first_column_polynomials_characterize
import Theorems.hex_58.hex_41.Thm_Formalism_MainNotions_flipOneThree_Pf_ShapeCovering_signed_minor_polynomials_characterize
import Theorems.hex_a1.hex_86.Thm_Formalism_MainNotions_flipOneThree_Pf_covY_eq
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : ExplicitMapOntoTwoLetters := by
  intro K _ m hm P Q x
  constructor
  · intro hx
    unfold twoSp tensorLat at hx
    refine Submodule.span_induction (p := fun x _ => ∃ f ∈ PolAB K (m + 1) P Q, PsiXY K m f = x) ?_
      ⟨0, Submodule.zero_mem _, map_zero _⟩ ?_ ?_ hx
    · rintro y ⟨F, hF, rfl⟩
      have ht := hF true
      have hf := hF false
      simp only [if_true, Bool.false_eq_true, if_false] at ht hf
      rw [ta_nuOf_vec m P hm] at ht
      rw [ta_nuOf_cov m Q] at hf
      obtain ⟨f1, h1, e1⟩ := (ShapeCovering.first_column_polynomials_characterize K m P (F true) hm).1 ht
      obtain ⟨f2, h2, e2⟩ := (ShapeCovering.signed_minor_polynomials_characterize K m Q (F false) hm).1 hf
      refine ⟨rename Sum.inl f1 * rename Sum.inr f2, ta_mul_mem_PolAB f1 f2 h1 h2, ?_⟩
      rw [covY_eq] at e2
      rw [map_mul, Psi_xs, Psi_ys, e1, e2, Fintype.prod_bool]
    · rintro x y _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f + g, Submodule.add_mem _ hf hg, map_add _ _ _⟩
    · rintro c x _ ⟨f, hf, rfl⟩
      exact ⟨c • f, Submodule.smul_mem _ _ hf, map_smul _ _ _⟩
  · rintro ⟨f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun v hv => ?_
    rw [ta_monomial_split, map_smul, map_mul, Psi_xs, Psi_ys]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun b : Bool => (cond b (rename (fun i : Fin (m + 1) => (i, (0 : Fin (m + 1))))
        (∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) K) ^ v (Sum.inl i)))
      (aeval (covY K m) (∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) K) ^ v (Sum.inr i))) :
        MvPolynomial (Fin (m + 1) × Fin (m + 1)) K), ?_, ?_⟩
    · intro b
      cases b
      · simp only [Bool.false_eq_true, if_false, cond_false]
        rw [ta_nuOf_cov m Q]
        refine (ShapeCovering.signed_minor_polynomials_characterize K m Q _ hm).2 ⟨_, ?_, rfl⟩
        have := ta_isHom_prodX (A := K) (fun i : Fin (m + 1) => v (Sum.inr i))
        rwa [show ∑ i : Fin (m + 1), v (Sum.inr i) = Q from (hf v hv).2] at this
      · simp only [if_true, cond_true]
        rw [ta_nuOf_vec m P hm]
        refine (ShapeCovering.first_column_polynomials_characterize K m P _ hm).2 ⟨_, ?_, rfl⟩
        have := ta_isHom_prodX (A := K) (fun i : Fin (m + 1) => v (Sum.inl i))
        rwa [show ∑ i : Fin (m + 1), v (Sum.inl i) = P from (hf v hv).1] at this
    · rw [Fintype.prod_bool]
      rfl
end Formalism.MainNotions.flipOneThree.Pf
