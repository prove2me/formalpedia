-- Prove2me | solution 1 for PI.NRCW.stepExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:37:44.050512+00:00
-- url     : https://prove2.me/submissions/bd69f598-bff9-4a84-a005-115f1f94aedc

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Theorems.hex_e4.hex_d8.Thm_PI_NRCW_coefX_sum
import Theorems.hex_ba.hex_52.Thm_PI_NRCW_coefX_eq_zero
import Theorems.hex_c3.hex_38.Thm_PI_NRCW_Xa_le_X
import Theorems.hex_13.hex_8b.Thm_PI_NRCW_frame_castSucc
import Theorems.hex_9f.hex_23.Thm_PI_NRCW_frame_last
import Theorems.hex_5e.hex_81.Thm_PI_NRCW_nlam_frame_mem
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
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution (D : D7) : StepExp D := by
  unfold StepExp
  intro Λ T G n hn
  obtain ⟨hE, hZ⟩ := nlam_frame_mem G hn

  have hmem : ∀ b : Fin (D.R.rS + 1), ∀ c : Fin D.R.rS, b.val ≤ c.val →
      G.fl.coefX (n (frame G b) - frame G b) c = 0 := by
    intro b
    induction b using Fin.lastCases with
    | last =>
      intro c hc
      rw [Fin.val_last] at hc
      exact absurd c.is_lt (by omega)
    | cast i =>
      intro c hc
      rw [frame_castSucc]
      exact coefX_eq_zero G.fl (hE i) c (by rwa [Fin.coe_castSucc] at hc)
  have hX : ∀ b : Fin (D.R.rS + 1), n (frame G b) - frame G b ∈ G.fl.X := by
    intro b
    induction b using Fin.lastCases with
    | last => rw [frame_last]; exact hZ
    | cast i => rw [frame_castSucc]; exact Xa_le_X G.fl _ (hE i)
  have hfm : ∀ c b : Fin (D.R.rS + 1), b.val ≤ c.val →
      fmat D G n c b = if c = b then 1 else 0 := by
    intro c b hbc
    have h0 : (if h : c.val < D.R.rS then
        G.fl.coefX (n (frame G b) - frame G b) ⟨c.val, h⟩ else 0) = 0 := by
      split_ifs with h
      · exact hmem b ⟨c.val, h⟩ hbc
      · rfl
    simp only [fmat, h0, add_zero]
  refine ⟨fun i j => ⟨fun hji => ?_, fun hij => ?_⟩, fun b => ?_⟩
  · have hv := Fin.lt_iff_val_lt_val.1 hji
    rw [hfm i j (by omega), if_neg (ne_of_gt hji)]
  · subst hij
    rw [hfm i i le_rfl, if_pos rfl]
  · have hsum := coefX_sum G.fl (hX b)
    have h1 : ∀ i : Fin D.R.rS, fmat D G n i.castSucc b • frame G i.castSucc =
        (if i.castSucc = b then (1 : D.host.E) else 0) • frame G i.castSucc +
          G.fl.coefX (n (frame G b) - frame G b) i • G.fl.e i := by
      intro i
      have hc : (if h : (i.castSucc : Fin (D.R.rS + 1)).val < D.R.rS then
          G.fl.coefX (n (frame G b) - frame G b) ⟨(i.castSucc : Fin (D.R.rS + 1)).val, h⟩ else 0) =
            G.fl.coefX (n (frame G b) - frame G b) i := by
        rw [dif_pos (by simp)]
        rfl
      simp only [fmat, hc, add_smul, frame_castSucc]
    have h2 : fmat D G n (Fin.last _) b = if Fin.last _ = b then 1 else 0 := by
      simp [fmat]
    have h3 : ∑ c : Fin (D.R.rS + 1), (if c = b then (1 : D.host.E) else 0) • frame G c = frame G b := by
      simp [ite_smul]
    rw [Fin.sum_univ_castSucc] at h3
    rw [Fin.sum_univ_castSucc]
    simp_rw [h1, h2, Finset.sum_add_distrib, hsum]
    rw [add_right_comm, h3]
    abel
end PI.NRCW
