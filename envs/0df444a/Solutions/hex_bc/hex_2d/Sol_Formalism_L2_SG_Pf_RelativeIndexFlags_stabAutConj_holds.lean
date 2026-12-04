-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.stabAutConj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:55.961371+00:00
-- url     : https://prove2.me/submissions/9adc7080-6b1d-42d0-8205-5b0777c30a7d

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_4f.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_LoUniConjTranspose
import Definitions.hex_9f.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_StabAutConjHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_26.hex_25.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key
import Theorems.hex_9b.hex_6f.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_det_loUni
import Theorems.hex_1c.hex_66.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_det_upUni
import Theorems.hex_a0.hex_50.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_exists_upUni
import Theorems.hex_7e.hex_cd.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_isAutLam_mul
import Theorems.hex_f6.hex_f3.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_loUni_conjTranspose
import Theorems.hex_8a.hex_f3.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_conj
import Theorems.hex_9b.hex_3c.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_inv
import Theorems.hex_01.hex_be.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_mul
import Theorems.hex_97.hex_4a.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_repM_inv
import Theorems.hex_a4.hex_6d.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_repM_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_S_Pv_Frames_conj_apply
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_4a.hex_5f.Thm_P2M_Formalism_L2_SG_Pf_RelativeIndexFlags_conj_key__f6dd741dc79e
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (hE : TermEqIff D u u') (hrows : IsRowReps D F0 what₂) : StabAutConjP D u u' F0 what₂ := by
  intro t w F₁ F₂ L₁ U₁ L₂ U₂ h1 h2
  obtain ⟨⟨hp1, hm1⟩, -, hL1, -, -⟩ := h1
  obtain ⟨⟨hp2, hm2⟩, -, hL2, -, -⟩ := h2
  have hrow : IsRowLat D F0 t.lam := hrows.1 t.lam t.mem
  have hrel := (hE F0 t.lam hrow ⟨F₁, hp1⟩ ⟨F₂, hp2⟩).1 (hm1.trans hm2.symm)
  obtain ⟨n, hn, m, hm, hfr, -⟩ := hrel
  have hfr' : ∀ a, frame F₂ a = (n * m) (frame F₁ a) := fun a => hfr a
  obtain ⟨N, hNu, hNr⟩ := exists_upUni hn
  have hNd : N.det = 1 := det_upUni hNu
  have hNu' : IsUnit N.det := by rw [hNd]; exact isUnit_one
  have hNHd : N.conjTranspose.det = 1 := by rw [Matrix.det_conjTranspose, hNd, star_one]
  obtain ⟨l1, hl1, hl1i⟩ : ∃ l : GLR D, (l : MatR D) = L₁ ∧ ((l⁻¹ : GLR D) : MatR D) = L₁⁻¹ :=
    ⟨unitOf L₁ (det_loUni hL1), rfl, rfl⟩
  obtain ⟨l2, hl2, hl2i⟩ : ∃ l : GLR D, (l : MatR D) = L₂ ∧ ((l⁻¹ : GLR D) : MatR D) = L₂⁻¹ :=
    ⟨unitOf L₂ (det_loUni hL2), rfl, rfl⟩
  obtain ⟨v, hv, hvi⟩ : ∃ l : GLR D, (l : MatR D) = N.conjTranspose ∧
      ((l⁻¹ : GLR D) : MatR D) = (N.conjTranspose)⁻¹ :=
    ⟨unitOf N.conjTranspose hNHd, rfl, rfl⟩
  have hv' : IsLoUni (v : MatR D) := by rw [hv]; exact loUni_conjTranspose hNu
  have hl1' : IsLoUni (l1 : MatR D) := by rw [hl1]; exact hL1
  have hl2' : IsLoUni (l2 : MatR D) := by rw [hl2]; exact hL2
  refine ⟨l2⁻¹ * v⁻¹ * l1, ?_, ?_⟩
  · have m1 : l1 ∈ loGen (D.R.rS + 1) D.host.E := Subgroup.subset_closure hl1'
    have m2 : l2 ∈ loGen (D.R.rS + 1) D.host.E := Subgroup.subset_closure hl2'
    have m3 : v ∈ loGen (D.R.rS + 1) D.host.E := Subgroup.subset_closure hv'
    exact mul_mem (mul_mem (inv_mem m2) (inv_mem m3)) m1
  · unfold stabAut cj
    rw [MonoidHom.map_closure]
    congr 1
    ext a
    constructor
    · rintro ⟨s₂, ⟨hs0, hs2⟩, uu₂, hrep₂, ha₂⟩
      refine ⟨(l2⁻¹ * v⁻¹ * l1)⁻¹ * a * (l2⁻¹ * v⁻¹ * l1), ?_, ?_⟩
      · refine ⟨n⁻¹ * s₂ * n, ⟨?_, ?_⟩, N⁻¹ * uu₂ * N, ?_, ?_⟩
        · exact nlam_mul (nlam_mul (nlam_inv hn) hs0) hn
        · have hc := (nlam_conj (isAutLam_mul _ hn.1 hm.1) hfr' s₂).1 hs2
          have e : n⁻¹ * s₂ * n = m * ((n * m)⁻¹ * s₂ * (n * m)) * m⁻¹ := by group
          rw [e]
          exact nlam_mul (nlam_mul hm hc) (nlam_inv hm)
        · exact repM_mul (repM_mul (repM_inv hNr hNu') hrep₂) hNr
        · rw [← hl2i, ← hl2] at ha₂
          rw [← hl1i, ← hl1, Units.val_mul, Units.val_mul, ha₂, conj_key']
          congr 2
          rw [hv, hvi]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, mul_assoc]
      · simp [MulAut.conj_apply, mul_assoc]
    · rintro ⟨a₁, ⟨s₁, ⟨hs0, hs1⟩, uu₁, hrep₁, ha₁⟩, rfl⟩
      refine ⟨n * s₁ * n⁻¹, ⟨?_, ?_⟩, N * uu₁ * N⁻¹, ?_, ?_⟩
      · exact nlam_mul (nlam_mul hn hs0) (nlam_inv hn)
      · refine (nlam_conj (isAutLam_mul _ hn.1 hm.1) hfr' _).2 ?_
        have e : (n * m)⁻¹ * (n * s₁ * n⁻¹) * (n * m) = m⁻¹ * s₁ * m := by group
        rw [e]
        exact nlam_mul (nlam_mul (nlam_inv hm) hs1) hm
      · exact repM_mul (repM_mul hNr hrep₁) (repM_inv hNr hNu')
      · rw [← hl1i, ← hl1] at ha₁
        rw [← hl2i, ← hl2]
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [Units.val_mul, Units.val_mul, ha₁, conj_key]
        congr 2
        rw [hv, hvi]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, mul_assoc]
end Formalism.L2.SG.Pf.RelativeIndexFlags
