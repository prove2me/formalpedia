-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admG5_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:52.055557+00:00
-- url     : https://prove2.me/submissions/df1ecebd-31b5-4c17-87a0-e1b029971044

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_4a.hex_02.Thm_Formalism_MainNotions_N_K_Norm_rN_ne
import Theorems.hex_2b.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_conjK_self
import Theorems.hex_91.hex_68.Thm_Formalism_MainNotions_N_K_Norm_toK_inj
import Theorems.hex_3a.hex_67.Thm_P2M_Formalism_MainNotions_N_K_Norm_map_smul_one__c9c5747644fe
import Theorems.hex_c6.hex_20.Thm_Formalism_MainNotions_N_K_Norm_map_quad
import Theorems.hex_fd.hex_4f.Thm_Formalism_MainNotions_N_K_Norm_conjAlg_apply
import Theorems.hex_59.hex_c3.Thm_Formalism_MainNotions_N_K_Norm_aeval_map
import Theorems.hex_cf.hex_28.Thm_Formalism_MainNotions_N_K_Norm_conj_sub_smul
import Theorems.hex_7e.hex_2d.Thm_Formalism_MainNotions_N_K_Norm_conj_sub_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : TruncatedSeriesCountingIdentities.admG5 i r) : TruncatedSeriesCountingIdentities.admG5 i (rN i r ρ π) := by
  intro w hw
  obtain ⟨hA, hB⟩ := h w hw
  have hK := conjK_self i r ρ π hd
  obtain ⟨P, Q, hPQ, hQP, hconj⟩ := hK
  have hA' : ∀ g, (rO D.nd i (rN i r ρ π) π g).map (toK D.nd i) = P * (rO D.nd i r π g).map (toK D.nd i) * Q :=
    fun g => by rw [hconj, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  refine ⟨fun hc x => ?_, fun hk hS hT => ?_⟩
  · obtain ⟨h1, Pm, hPm⟩ := hA hc x
    by_cases hx : x = π
    · subst hx
      let uP : GL (Fin D.R.nV) (KK D.nd i) := ⟨P, Q, hPQ, hQP⟩
      refine ⟨fun γ hγ => ?_, uP * Pm, fun γ hγ => ?_⟩
      · apply Matrix.map_injective (toK_inj i)
        show (((rO D.nd i (rN i r ρ x) x γ) - 1) * ((rO D.nd i (rN i r ρ x) x γ) - chi1 D.nd i γ • 1)).map
          (algebraMap (D.nd.O i) (KK D.nd i)) = (0 : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).map (toK D.nd i)
        rw [map_quad, Matrix.map_zero _ (map_zero _)]
        have e1 : (rO D.nd i (rN i r ρ x) x γ).map (algebraMap (D.nd.O i) (KK D.nd i)) =
            P * (rO D.nd i r x γ).map (toK D.nd i) * Q := hA' γ
        rw [e1, conj_sub_one P Q hPQ, conj_sub_smul P Q hPQ]
        have e2 := congrArg (fun M => M.map (algebraMap (D.nd.O i) (KK D.nd i))) (h1 γ hγ)
        beta_reduce at e2
        rw [map_quad, Matrix.map_zero _ (map_zero _)] at e2
        have e3 : P * ((rO D.nd i r x γ).map (toK D.nd i) - 1) * Q *
            (P * ((rO D.nd i r x γ).map (toK D.nd i) - algebraMap (D.nd.O i) (KK D.nd i) (chi1 D.nd i γ) • 1) * Q) =
            P * (((rO D.nd i r x γ).map (toK D.nd i) - 1) *
              ((rO D.nd i r x γ).map (toK D.nd i) - algebraMap (D.nd.O i) (KK D.nd i) (chi1 D.nd i γ) • 1)) * Q := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
        rw [e3]
        erw [e2]
        rw [Matrix.mul_zero, Matrix.zero_mul]
      · have key : (((uP * Pm)⁻¹ * mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (rN i r ρ x x) γ * (uP * Pm) :
            GL (Fin D.R.nV) (KK D.nd i)) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) =
            ((Pm⁻¹ * mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (r x) γ * Pm : GL (Fin D.R.nV) (KK D.nd i)) :
              Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) := by
          simp only [Units.val_mul, mul_inv_rev]
          have e1 : ((mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (rN i r ρ x x) γ : GL (Fin D.R.nV) (KK D.nd i)) :
              Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) =
              P * ((mapRep (algebraMap (D.nd.O i) (KK D.nd i)) (r x) γ : GL (Fin D.R.nV) (KK D.nd i)) :
                Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) * Q := hA' γ
          have e2 : ((uP⁻¹ : GL (Fin D.R.nV) (KK D.nd i)) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = Q := rfl
          have e3 : ((uP : GL (Fin D.R.nV) (KK D.nd i)) : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)) = P := rfl
          rw [e1, e2, e3]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, ← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
        rw [key]
        exact hPm γ hγ
    · rw [rN_ne i r ρ π hx]
      exact ⟨h1, Pm, hPm⟩
  · obtain ⟨Pp, hu, hP⟩ := hB hk hS hT
    refine ⟨Pp, hu, fun x γ hγ => ?_⟩
    have h0 := hP x γ hγ
    by_cases hx : x = π
    · subst hx
      set p := Pp.map ((Pi.evalRingHom (fun _ : D.nd.X i => D.nd.O i) x).comp (D.nd.T i).val.toRingHom) with hp
      apply Matrix.map_injective (toK_inj i)
      show (Polynomial.aeval (rO D.nd i (rN i r ρ x) x (D.nd.gam0 i w)) p *
          (rO D.nd i (rN i r ρ x) x γ - chi1 D.nd i γ • 1)).map (algebraMap (D.nd.O i) (KK D.nd i)) =
        (0 : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).map (toK D.nd i)
      rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), map_smul_one', aeval_map, Matrix.map_zero _ (map_zero _)]
      have e1 : ∀ g, (rO D.nd i (rN i r ρ x) x g).map (algebraMap (D.nd.O i) (KK D.nd i)) =
          conjAlg (O := D.nd.O i) P Q hPQ hQP ((rO D.nd i r x g).map (toK D.nd i)) := hA'
      rw [e1, e1, Polynomial.aeval_algHom_apply, conjAlg_apply, conjAlg_apply, conj_sub_smul P Q hPQ]
      have e2 := congrArg (fun M => M.map (algebraMap (D.nd.O i) (KK D.nd i))) h0
      beta_reduce at e2
      rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), map_smul_one', aeval_map, Matrix.map_zero _ (map_zero _)] at e2
      have e3 : ∀ X Y : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i), P * X * Q * (P * Y * Q) = P * (X * Y) * Q := by
        intro X Y
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
      rw [e3]
      erw [e2]
      rw [Matrix.mul_zero, Matrix.zero_mul]
    · rw [rN_ne i r ρ π hx]
      exact h0
end Formalism.MainNotions.N.K.Norm
