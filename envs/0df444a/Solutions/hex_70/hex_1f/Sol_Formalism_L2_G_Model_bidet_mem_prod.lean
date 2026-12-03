-- Prove2me | solution 1 for Formalism.L2.G.Model.bidet_mem_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:27.019619+00:00
-- url     : https://prove2.me/submissions/50fd7df9-b16b-4cac-b701-fadd5c47c222

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Theorems.hex_b7.hex_b9.Thm_Formalism_L2_G_Model_shapeDeg_succ
import Theorems.hex_85.hex_98.Thm_Formalism_L2_G_Model_shapeDeg_antitone
import Theorems.hex_27.hex_2f.Thm_Formalism_L2_G_Model_initMinor_mem
import Theorems.hex_18.hex_13.Thm_Formalism_L2_G_Model_prodSpan_mul_left
import Theorems.hex_db.hex_fc.Thm_Formalism_L2_G_Model_prodSpan_mul_right
import Theorems.hex_46.hex_c4.Thm_Formalism_L2_G_Model_split_om
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_94.hex_5a.Thm_Formalism_GradedWeylDivisibility_dualWeylMul
import Theorems.hex_4c.hex_ab.Thm_Formalism_GradedWeylDivisibility_initMinor_mem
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] (r n : ℕ) : ∀ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n)
    (I : ∀ k, Fin (sz k) → Fin r) (ν ν' : Fin n → ℕ), Antitone ν → Antitone ν' → shapeDeg sz = ν + ν' →
    bideterminant R sz hsz I ∈ ProdSpan R r n ν ν' := by
  intro K
  induction K with
  | zero =>
    intro sz hsz I ν ν' _ _ h
    have h0 : ∀ t, ν t + ν' t = 0 := by
      intro t
      have := congrFun h t
      simp only [shapeDeg, Pi.add_apply] at this
      rw [← this]
      simp
    have e1 : ν = 0 := funext fun t => by have := h0 t; simp only [Pi.zero_apply]; omega
    have e2 : ν' = 0 := funext fun t => by have := h0 t; simp only [Pi.zero_apply]; omega
    subst e1 e2
    apply Submodule.subset_span
    have h1 := (dualWeylMul R r n 0 0 1 1).2
    exact ⟨1, h1, 1, h1, by simp [bideterminant]⟩
  | succ K ih =>
    intro sz hsz I ν ν' hν hν' h
    have hb : bideterminant R sz hsz I = bideterminant R (fun k : Fin K => sz k.castSucc) (fun k => hsz k.castSucc)
        (fun k => I k.castSucc) * initMinor R (I (Fin.last K)) (hsz (Fin.last K)) := by
      unfold bideterminant
      rw [Fin.prod_univ_castSucc]
    rw [shapeDeg_succ] at h
    have hm := initMinor_mem R (I (Fin.last K)) (hsz (Fin.last K))
    rw [hb]
    rcases split_om (hsz (Fin.last K)) ν ν' _ hν hν' (shapeDeg_antitone _) h.symm with ⟨ν₁, h1, h2⟩ | ⟨ν₁, h1, h2⟩
    · rw [h2]
      refine prodSpan_mul_left R r n ν₁ ν' _ _ hm _ (ih _ _ _ ν₁ ν' h1 hν' ?_)
      rw [h2] at h
      funext t
      have := congrFun h t
      simp only [Pi.add_apply] at this ⊢
      omega
    · rw [h2]
      refine prodSpan_mul_right R r n ν ν₁ _ _ hm _ (ih _ _ _ ν ν₁ hν h1 ?_)
      rw [h2] at h
      funext t
      have := congrFun h t
      simp only [Pi.add_apply] at this ⊢
      omega
end Formalism.L2.G.Model
