-- Prove2me | solution 1 for MassDataIdxSteps.stAdaptQ_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:21:24.022778+00:00
-- url     : https://prove2.me/submissions/fe1f4d7d-aed2-4735-9118-f09be6987e8f

import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Definitions.hex_9f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsAdaptedColumn
import Theorems.hex_19.hex_e3.Thm_MassDataIdxSteps_firstCoords_adapted_column
import Theorems.hex_65.hex_a0.Thm_MassDataIdxSteps_secondCoords_adapted_column
import Theorems.hex_f9.hex_7b.Thm_MassDataIdxSteps_frame_castSucc_vector_eq
import Theorems.hex_6e.hex_19.Thm_MassDataIdxSteps_frame_last_vector_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_26.Thm_MassDataIdxSteps_adq_ee
import Theorems.hex_2b.hex_de.Thm_MassDataIdxSteps_adq_ef
import Theorems.hex_80.hex_d5.Thm_MassDataIdxSteps_adq_ez
import Theorems.hex_9e.hex_e3.Thm_MassDataIdxSteps_adq_gl
import Theorems.hex_08.hex_2e.Thm_MassDataIdxSteps_adq_proj_e
import Theorems.hex_95.hex_80.Thm_MassDataIdxSteps_adq_tau_inv
import Theorems.hex_18.hex_96.Thm_MassDataIdxSteps_adq_ze
import Theorems.hex_34.hex_39.Thm_MassDataIdxSteps_adq_zf
import Theorems.hex_fd.hex_3d.Thm_MassDataIdxSteps_exists_GL_latBasis_of_isSplitEquiv
import Theorems.hex_5b.hex_52.Thm_MassDataIdxSteps_exists_split_eps
import Theorems.hex_2e.hex_d9.Thm_MassDataIdxSteps_latBasis_mulGL
import Theorems.hex_14.hex_b5.Thm_MassDataIdxSteps_secondCoords_projection_orth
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) :
    StAdaptQ X u p := by
  obtain ⟨θ, hθ, hε⟩ := exists_split_eps X p
  obtain ⟨Q, hL⟩ := exists_GL_latBasis_of_isSplitEquiv X p θ hθ
  obtain ⟨c, hc⟩ := adq_gl X hb u p θ Q hθ hε hL
  have hτ := (adq_tau_inv X hb u p θ Q hθ hL).2
  refine ⟨θ, hθ, Q * glK (OvA X p) c, Fin.lastCases (adqTau X u p θ Q) (fun _ => 1), ?_, ?_, ?_,
    latBasis_mulGL X p θ Q hL c⟩
  · intro b
    induction b using Fin.lastCases with
    | last => dsimp only; rw [Fin.lastCases_last]; exact hτ
    | cast a => dsimp only; rw [Fin.lastCases_castSucc]; exact one_ne_zero
  · intro b
    show crd1 X p θ (Q * glK (OvA X p) c) _ = _
    induction b using Fin.lastCases with
    | last =>
      rw [frame_last_vector_eq]
      have hp : pe (k := D.R.k) (Fin.last D.R.rS) = zI := by simp [pe]
      rw [hp]
      exact firstCoords_adapted_column X hb u p θ Q c hc _ zI rfl
    | cast a =>
      rw [frame_castSucc_vector_eq]
      have hp : pe (k := D.R.k) (Fin.castSucc a) = Sum.inl a := by simp [pe]
      rw [hp]
      exact firstCoords_adapted_column X hb u p θ Q c hc _ (Sum.inl a) rfl
  · intro b
    show crd2 X p θ (Q * glK (OvA X p) c) _ = _
    funext t
    rw [secondCoords_adapted_column X hb u p θ Q c hc]
    induction b using Fin.lastCases with
    | last =>
      rw [frame_last_vector_eq]
      dsimp only
      rw [Fin.lastCases_last]
      have hp : pf (k := D.R.k) (Fin.last D.R.rS) = zI := by simp [pf]
      rw [hp]
      rcases t with a | ((i | v) | c')
      · rw [show adqCol X hb u p θ Q (Sum.inl a) = crd1 X p θ Q (adqE X p a) from rfl]
        rw [adq_ze X u p θ Q hθ]
        simp [zI]
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inl (Sum.inl i))) = adqProj X u p θ Q
          (crd1 X p θ Q (adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) from rfl]
        rw [secondCoords_projection_orth X u p θ Q hθ hτ]
        simp [zI]
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inl (Sum.inr v))) = crd1 X p θ Q (adqZ X u p) from rfl]
        have hv : v = () := rfl
        subst hv
        simp [zI, adqTau]
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inr c')) = crd1 X p θ Q (adqF X p (Fin.rev c')) from rfl]
        rw [adq_zf X u p θ Q hθ]
        simp [zI]
    | cast b =>
      rw [frame_castSucc_vector_eq]
      dsimp only
      rw [Fin.lastCases_castSucc]
      have hp : pf (k := D.R.k) (Fin.castSucc b) = Sum.inr (Sum.inr (Fin.rev b)) := by simp [pf]
      rw [hp]
      rcases t with a | ((i | v) | c')
      · rw [show adqCol X hb u p θ Q (Sum.inl a) = crd1 X p θ Q (adqE X p a) from rfl]
        rw [adq_ee X p θ Q u hθ]
        simp
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inl (Sum.inl i))) = adqProj X u p θ Q
          (crd1 X p θ Q (adqM X hb u p *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) from rfl]
        rw [adq_proj_e X u p θ Q hθ]
        simp
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inl (Sum.inr v))) = crd1 X p θ Q (adqZ X u p) from rfl]
        rw [adq_ez X u p θ Q hθ]
        simp
      · rw [show adqCol X hb u p θ Q (Sum.inr (Sum.inr c')) = crd1 X p θ Q (adqF X p (Fin.rev c')) from rfl]
        rw [adq_ef X p θ Q u hθ]
        by_cases h : c' = Fin.rev b
        · subst h
          simp
        · have h' : b ≠ Fin.rev c' := fun e => h (by rw [e, Fin.rev_rev])
          simp [h, h']
end MassDataIdxSteps
