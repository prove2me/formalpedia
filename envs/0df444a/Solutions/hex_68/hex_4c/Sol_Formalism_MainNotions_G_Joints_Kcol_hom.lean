-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Kcol_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:53.3153+00:00
-- url     : https://prove2.me/submissions/be49aee5-f1c3-4e39-bc24-5f35698696c5

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_b1.hex_50.Thm_Formalism_MainNotions_G_Joints_colStep_hom
import Theorems.hex_e4.hex_a2.Thm_Formalism_MainNotions_G_Joints_colStep_same
import Theorems.hex_4d.hex_e9.Thm_Formalism_MainNotions_G_Joints_Kcol_succ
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
theorem _root_.solution (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) :
    ∀ j, j ≤ N → ∀ J, HomD (fun i : Fin N => if i.val < j ∧ IsUsed mu c i then 1 else 0) (Kcol R mu c j J) := by
  intro j
  induction j with
  | zero =>
    intro _ J m hm i
    have hm0 : m = 0 := by
      by_contra hne
      have hm' : m ∈ (extOne J : MvPolynomial (Fin N × Fin n) R).support := hm
      unfold extOne at hm'
      split_ifs at hm' with h
      · apply (MvPolynomial.mem_support_iff.1 hm')
        rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
      · simp at hm'
    subst hm0
    simp [multideg]
  | succ j ih =>
    intro hj J
    have hlt : j < N := hj
    rw [Kcol_succ R mu c j hlt]
    have ih' := ih (by omega)
    by_cases hu : IsUsed mu c ⟨j, hlt⟩
    · have hde : (fun i : Fin N => if i.val < j + 1 ∧ IsUsed mu c i then 1 else 0) =
          fun i => (if i = (⟨j, hlt⟩ : Fin N) then 1 else 0) + (if i.val < j ∧ IsUsed mu c i then 1 else 0) := by
        funext i
        by_cases hi : i = ⟨j, hlt⟩
        · subst hi
          simp [hu]
        · have h1 : i.val ≠ j := fun h => hi (Fin.ext h)
          have h2 : i.val < j + 1 ↔ i.val < j := by omega
          simp [hi, h2]
      rw [hde]
      exact colStep_hom c _ _ hu ⟨j, hlt⟩ _ ih' J
    · have hsame : colH (mu (⟨j, hlt⟩ : Fin N).castSucc) c = colH (mu (⟨j, hlt⟩ : Fin N).succ) c := not_not.1 hu
      rw [hsame, colStep_same]
      have hde : (fun i : Fin N => if i.val < j + 1 ∧ IsUsed mu c i then 1 else 0) =
          fun i => (if i.val < j ∧ IsUsed mu c i then 1 else 0) := by
        funext i
        by_cases hi : i = ⟨j, hlt⟩
        · subst hi
          simp [hu]
        · have h1 : i.val ≠ j := fun h => hi (Fin.ext h)
          have h2 : i.val < j + 1 ↔ i.val < j := by omega
          simp [h2]
      rw [hde]
      exact ih' J
end Formalism.MainNotions.G.Joints
