-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.column_height_le_used_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:27:55.203666+00:00
-- url     : https://prove2.me/submissions/8c231d44-6f20-4c52-bb29-25f78b367a90

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_50.hex_9b.Thm_Formalism_MainNotions_G_Joints_colH_strip
import Theorems.hex_90.hex_15.Thm_Formalism_MainNotions_G_Joints_strip_le_one
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (c : ℤ)
    (hc : 1 ≤ c) : ∀ k (hk : k < N + 1), colH (P.mu ⟨k, hk⟩) c ≤
      (Finset.univ.filter fun j : Fin N => j.val < k ∧ LL.vec j = true ∧ IsUsed P.mu c j).card := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (⟨0, hk⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, P.zero]
    have h1 : colH (0 : Fin r → ℤ) c = 0 := by
      unfold colH
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _
      simp only [Pi.zero_apply]
      omega
    omega
  | succ k ih =>
    intro hk
    have hlt : k < N := by omega
    have ih' := ih (by omega)
    have hsub : (univ.filter fun j : Fin N => j.val < k ∧ LL.vec j = true ∧ IsUsed P.mu c j) ⊆
        (univ.filter fun j : Fin N => j.val < k + 1 ∧ LL.vec j = true ∧ IsUsed P.mu c j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨by omega, hj.2⟩
    have hmono := Finset.card_le_card hsub
    have hstep := P.step ⟨k, hlt⟩
    have e1 : (⟨k, by omega⟩ : Fin (N + 1)) = (⟨k, hlt⟩ : Fin N).castSucc := rfl
    have e2 : (⟨k + 1, hk⟩ : Fin (N + 1)) = (⟨k, hlt⟩ : Fin N).succ := rfl
    rw [e2]
    rw [e1] at ih'
    by_cases hv : LL.vec ⟨k, hlt⟩ = true
    · rw [if_pos hv] at hstep
      have h1 := colH_strip hstep.1 c
      have h2 := strip_le_one hstep (P.dom _) c
      by_cases hu : IsUsed P.mu c ⟨k, hlt⟩
      · have hss := (Finset.ssubset_iff_of_subset hsub).2 ⟨⟨k, hlt⟩, by simp [hv, hu], by simp⟩
        have := Finset.card_lt_card hss
        omega
      · have h3 : colH (P.mu (⟨k, hlt⟩ : Fin N).castSucc) c = colH (P.mu (⟨k, hlt⟩ : Fin N).succ) c := not_not.1 hu
        omega
    · rw [if_neg hv] at hstep
      have h1 := colH_strip hstep.1 c
      omega
end Formalism.MainNotions.G.Joints
