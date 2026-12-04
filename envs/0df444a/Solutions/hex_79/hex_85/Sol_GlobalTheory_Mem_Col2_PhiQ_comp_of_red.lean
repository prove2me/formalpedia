-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PhiQ_comp_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:28:56.354593+00:00
-- url     : https://prove2.me/submissions/9c2e274a-2511-46ce-84ae-202b7fdf2bb7

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_a8.Thm_GlobalTheory_TopStep_CongQ_div_iff
import Theorems.hex_b6.hex_98.Thm_GlobalTheory_TopStep_congQ_zero
import Theorems.hex_cd.hex_15.Thm_GlobalTheory_TopStep_entB_zero
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_TopStep_intAt_div_of_redP
import Theorems.hex_51.hex_43.Thm_GlobalTheory_TopStep_intAt_sub
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub
import Theorems.hex_bc.hex_ee.Thm_GlobalTheory_TopStep_unitV_det_congr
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
    (hq : ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r c' n' n : ℕ) (hc : c' = 0) (κ : GLint E n P)
    (hκ : TopStep.redGL n P κ = 1) (x : HomE E (n' + c') (n + 0)) :
    LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n (κ.1.toLinearMap ∘ₗ x) = LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n x := by
  have supp : ∀ y : HomE E (n' + c') (n + 0), LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n y ≠ 0 →
      ∀ s : Fin n', y (Pi.single ⟨s.1, by omega⟩ 1) ∈ stdAt E n P := fun y hy s => by
    refine TopStep.mem_stdAt.2 fun l => ?_
    unfold LocE.PhiQ at hy
    split_ifs at hy with h
    · have := h.1 l.1 s.1 l.2 (by omega)
      rwa [TopStep.entB_zero _ _ _ _ _ hc, dif_pos ⟨l.2, s.2⟩] at this
    · exact absurd rfl hy
  by_cases hy : ∀ s : Fin n', x (Pi.single ⟨s.1, by omega⟩ 1) ∈ stdAt E n P
  · have h : ∀ p p', TopStep.CongQ P (LocE.entB (qOf P) k₀ c' n' 0 n 0 0 (κ.1.toLinearMap ∘ₗ x : HomE E (n' + c') (n + 0)) p p')
        (LocE.entB (qOf P) k₀ c' n' 0 n 0 0 x p p') := fun p p' => by
      rw [TopStep.entB_zero _ _ _ _ _ hc, TopStep.entB_zero _ _ _ _ _ hc]
      split_ifs with h
      · have h1 := TopStep.mem_stdAt.1 (TopStep.glint_mem κ (hy ⟨p', h.2⟩)) ⟨p, h.1⟩
        have h2 := TopStep.mem_stdAt.1 (hy ⟨p', h.2⟩) ⟨p, h.1⟩
        refine ⟨h1, h2, TopStep.intAt_div_of_redP hq (TopStep.intAt_sub h1 h2) ?_⟩
        have h3 := congrFun (TopStep.redV_redGL κ (hy ⟨p', h.2⟩)) ⟨p, h.1⟩
        rw [hκ, Units.val_one, Matrix.one_mulVec] at h3
        exact (TopStep.reduction_sub h1 h2).trans (sub_eq_zero.2 h3)
      · exact TopStep.congQ_zero
    unfold LocE.PhiQ
    refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ ?_ rfl
    · simp only [(h _ _).1, (h _ _).2.1, (h _ _).div_iff]
    · exact TopStep.unitV_det_congr _ fun s s' => h s.1 s'.1
  · have h1 : LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n x = 0 := by
      by_contra h
      exact hy (supp _ h)
    have h2 : LocE.PhiQ (qOf P) ξ k₀ r c' n' 0 n (κ.1.toLinearMap ∘ₗ x) = 0 := by
      by_contra h
      exact hy fun s => (κ.2 _).1 (supp _ h s)
    rw [h1, h2]
end GlobalTheory.Mem.Col2
