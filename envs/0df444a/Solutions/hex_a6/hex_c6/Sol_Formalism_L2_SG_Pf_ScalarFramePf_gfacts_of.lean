-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.gfacts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:53.896963+00:00
-- url     : https://prove2.me/submissions/a3e93aee-8869-4cba-83f3-5c077d17b738

import Mathlib
import Definitions.hex_ee.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfK
import Definitions.hex_9b.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfL
import Theorems.hex_91.hex_8d.Thm_Formalism_L2_SG_Pf_ScalarFramePf_span_sum_elim_frameAct
import Theorems.hex_08.hex_b1.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Gval_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0f.hex_9c.Thm_Formalism_L2_SG_Pf_ScalarFramePf_GDl_frameAct_r
import Theorems.hex_6d.hex_76.Thm_Formalism_L2_SG_Pf_ScalarFramePf_GDl_frameAct_top
import Theorems.hex_93.hex_25.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Gom_frameAct
import Theorems.hex_e3.hex_8c.Thm_Formalism_L2_SG_Pf_ScalarFramePf_X_le_spanE_of_conv
import Theorems.hex_47.hex_1d.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xflag_top
import Theorems.hex_ca.hex_c5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xs_frameAct_inv
import Theorems.hex_86.hex_a2.Thm_Formalism_L2_SG_Pf_ScalarFramePf_Xs_fvec
import Theorems.hex_3b.hex_00.Thm_Formalism_L2_SG_Pf_ScalarFramePf_frameAct_last_sub
import Theorems.hex_b3.hex_f7.Thm_Formalism_L2_SG_Pf_ScalarFramePf_hT_X_X
import Theorems.hex_57.hex_4a.Thm_Formalism_L2_SG_Pf_ScalarFramePf_scal_dir
import Theorems.hex_6c.hex_44.Thm_Formalism_L2_SG_Pf_ScalarFramePf_scal_om
import Theorems.hex_d1.hex_72.Thm_Formalism_L2_SG_Pf_ScalarFramePf_theta_eq
import Theorems.hex_d3.hex_3e.Thm_Formalism_L2_SG_Pf_ScalarFramePf_ylift_beta
import Theorems.hex_5e.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_ylift_tr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_0d.hex_80.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__frameAct_77f4e667ca94
import Theorems.hex_13.hex_a2.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_ylift_tr__eb70df21cf3e
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_e6.hex_21.Thm_PI_PairCorankPos_W_linIndep
import Theorems.hex_00.hex_d9.Thm_PI_ScalarPairDr_W_UUE_eq
import Theorems.hex_74.hex_8b.Thm_PI_ScalarPairDr_W_finrank_orth
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_b8.hex_59.Thm_PI_ScalarPairDr_W_mem_ThPairs
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_bf.hex_c0.Thm_PI_ScalarPairDr_W_mem_orth_span
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_92.hex_77.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_hS
import Theorems.hex_f6.hex_d9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_gram_matrix_nondegenerate
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open PI.ScalarPairDr.W (mem_orth hT_swap orth_orth finrank_orth fvec_castSucc fvec_last mem_orth_span
  mem_ThPairs)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (F : LFlag (VS D) D.R.rS T) (F' F'' : LFlag (VS D) D.R.rS T')
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hF : FixedHyp D Λ F) (hl' : IsLift Λ F') (hl'' : IsLift Λ F'') (hc' : IsFixedConv Λ (gS D) F')
    (hc'' : IsFixedConv Λ (gS D) F'') (hP : IsPair Λ F F' F'' β (gS D))
    (hs : Lat.s0 Λ F F' F'' β D.R.k = 1) (hsc : IsScalar Λ F F' F'' β)
    (hG' : Gval F F' ≠ 0) (hG'' : Gval F F'' ≠ 0) (hT0 : T ≠ 0) (hT0' : T' ≠ 0) :
    GFacts Λ (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) β := by
  obtain ⟨hlat, -, hlF, hcF⟩ := hF
  have hξ1 := admissibility_witness_unitriangular Λ F F'
  have hξ2 := admissibility_witness_unitriangular Λ F F''
  have hη1 := inv_unitri _ hξ1.1 hξ1.2
  have hη2 := inv_unitri _ hξ2.1 hξ2.2
  have hXF := X_le_spanE_of_conv Λ F _ hcF
  have hXF' := X_le_spanE_of_conv Λ F' _ hc'
  have hXF'' := X_le_spanE_of_conv Λ F'' _ hc''
  have hU1 := PI.ScalarPairDr.W.UUE_eq Λ F F' hlF.2 hl'.2 hXF hXF'
  have hU2 := PI.ScalarPairDr.W.UUE_eq Λ F F'' hlF.2 hl''.2 hXF hXF''
  have hGN1 := PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate (VS D) Λ F F' hlat hlF hl' hG'
  have hGN2 := PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate (VS D) Λ F F'' hlat hlF hl'' hG''
  have hn := PI.UnitaryGroupMassFormula.BetaLUniq.finrank_hS D
  obtain ⟨hTh, hTh''⟩ := theta_eq Λ D.R.k F F' F'' β hn hGN1.1 hGN2.1 hU1 hG' hs
  have hXg1 : Xs (S := VS D) (frameAct (frame F') (admXi D Λ F F')⁻¹) = Xsp F' :=
    (Xs_frameAct_inv _ _ hξ1.1 hξ1.2).trans (Xs_fvec F'.fl)
  have hXg2 : Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) = Xsp F'' :=
    (Xs_frameAct_inv _ _ hξ2.1 hξ2.2).trans (Xs_fvec F''.fl)
  have hsp1 : Submodule.span D.host.E (Set.range (Sum.elim (frame F) (frameAct (frame F') (admXi D Λ F F')⁻¹))) =
      UUE Λ F F' := (span_sum_elim_frameAct F F' _ hξ1.1 hξ1.2).trans hU1.symm
  have hsp2 : Submodule.span D.host.E (Set.range (Sum.elim (frame F) (frameAct (frame F'') (admXi D Λ F F'')⁻¹))) =
      UUE Λ F F'' := (span_sum_elim_frameAct F F'' _ hξ2.1 hξ2.2).trans hU2.symm
  have hPX : (Xsp F').map (β : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp F'' := by
    rw [← Xflag_top, ← Xflag_top]
    exact hP.2.1 D.R.rS
  have hβX : ∀ x ∈ Xsp F', β x ∈ Xsp F'' := fun x hx => hPX ▸ Submodule.mem_map_of_mem hx
  have hβX' : ∀ x ∈ Xsp F'', β.symm x ∈ Xsp F' := by
    intro x hx
    rw [← hPX] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hy
  have hiso : ∀ x y, (VS D).hT (β x) (β y) = (VS D).hT x y := fun x y => hP.1.1 x y
  have hβz : β F'.fl.z = F''.fl.z := hP.2.2.1

  rw [show (frame F) = F.fl.fvec from rfl]
  have rT1 := GDl_frameAct_top F.fl.fvec F'.fl.fvec _ hη1.1 hη1.2
  have rT2 := GDl_frameAct_top F.fl.fvec F''.fl.fvec _ hη2.1 hη2.2
  have rR1 := GDl_frameAct_r F.fl.fvec F'.fl.fvec _ hη1.1 hη1.2
  have rR2 := GDl_frameAct_r F.fl.fvec F''.fl.fvec _ hη2.1 hη2.2
  have rO'1 := Gom'_frameAct F.fl.fvec F'.fl.fvec _ hη1.1 hη1.2
  have rO'2 := Gom'_frameAct F.fl.fvec F''.fl.fvec _ hη2.1 hη2.2
  have rO1 := Gom_frameAct F.fl.fvec F'.fl.fvec _ hη1.1 hη1.2
  have rO2 := Gom_frameAct F.fl.fvec F''.fl.fvec _ hη2.1 hη2.2
  have hind' : LinearIndependent D.host.E F'.fl.fvec := by
    have := (PI.PairCorankPos.W.linIndep F.fl F'.fl hG').comp Sum.inr Sum.inr_injective
    rwa [Sum.elim_comp_inr] at this
  have hind'' : LinearIndependent D.host.E F''.fl.fvec := by
    have := (PI.PairCorankPos.W.linIndep F.fl F''.fl hG'').comp Sum.inr Sum.inr_injective
    rwa [Sum.elim_comp_inr] at this
  have key1 := fun h => scal_dir Λ F F' F'' hlF.2 hl'.2 hl''.2 hT0 hU2
    (fun y hy hyo => ylift_tr Λ F F' F'' β hTh hy hyo)
    (fun y hy1 hy2 α α' h => (hsc y hy1 y hy2 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      (by rw [sub_self]; exact Submodule.zero_mem _) (by rw [map_zero, sub_zero]; exact Submodule.zero_mem _)
      α α').2 h) hind' h
  have key2 := fun h => scal_dir Λ F F'' F' hlF.2 hl''.2 hl'.2 hT0 hU1
    (fun y hy hyo => ylift_tr' Λ F F' F'' β hTh'' hy hyo)
    (fun y hy1 hy2 α α' h => (hsc y hy2 y hy1 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      (by rw [sub_self]; exact Submodule.zero_mem _) (by rw [map_zero, sub_zero]; exact Submodule.zero_mem _)
      α α').1 h) hind'' h
  have keyom := fun h => scal_om Λ F F' F'' β hlF.2 hl'.2 hl''.2 hT0' hiso hβX' hβz hU1
    (fun y hy hyo => ylift_beta Λ F F' F'' β hiso hβX' hTh'' hy hyo)
    (fun y' hy1 hy2 α α' h => (hsc 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) y' hy1 (β y') hy2
      (by rw [sub_self]; exact Submodule.zero_mem _) (by rw [sub_self]; exact Submodule.zero_mem _)
      α α').1 h) h
  have hG'e := Gval_eq F F'
  have hG''e := Gval_eq F F''
  set D1 := GDl F.fl.fvec F'.fl.fvec (D.R.rS + 1) with hD1
  set D2 := GDl F.fl.fvec F''.fl.fvec (D.R.rS + 1) with hD2
  set R1 := GDl F.fl.fvec F'.fl.fvec D.R.rS with hR1
  set R2 := GDl F.fl.fvec F''.fl.fvec D.R.rS with hR2

  have hrel : R1 * D2 = R2 * D1 ∧
      D2 • Gom' F.fl.fvec F'.fl.fvec - D1 • Gom' F.fl.fvec F''.fl.fvec ∈ Xsp F ∧
      star D2 • β (Gom F.fl.fvec F'.fl.fvec) - star D1 • Gom F.fl.fvec F''.fl.fvec ∈ Xsp F'' := by
    by_cases h1 : D1 = 0
    · by_cases h2 : D2 = 0
      · rw [h1, h2]
        simp
      · exfalso
        have k := (key2 h2).2
        rw [h1, zero_mul, mul_eq_zero] at k
        rcases k with k | k
        · exact h2 k
        · apply hG'
          rw [hG'e, h1, k]
          simp
    · obtain ⟨⟨x, hx, hxe⟩, k⟩ := key1 h1
      have h2 : D2 ≠ 0 := by
        intro h2
        rw [h2, zero_mul, mul_eq_zero] at k
        rcases k with k | k
        · exact h1 k
        · apply hG''
          rw [hG''e, h2, k]
          simp
      refine ⟨by linear_combination (-1 : D.host.E) * k, ?_, keyom h2⟩
      have e : D2 • Gom' F.fl.fvec F'.fl.fvec - D1 • Gom' F.fl.fvec F''.fl.fvec = -(D1 • x) := by
        rw [hxe, smul_sub]
        abel
      rw [e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hx)
  refine ⟨hiso, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [← hP.1.2]
    exact ⟨v, hv, rfl⟩
  · intro v hv
    rw [← hP.1.2] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    show β.symm (β w) ∈ Λ
    rw [LinearEquiv.symm_apply_apply]
    exact hw
  · intro a
    show _ ∈ Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹)
    rw [hXg2]
    exact hβX _ (hXg1 ▸ Submodule.subset_span ⟨a, rfl⟩)
  · intro a
    show _ ∈ Xs (S := VS D) (frameAct (frame F') (admXi D Λ F F')⁻¹)
    rw [hXg1]
    exact hβX' _ (hXg2 ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have h1 := frameAct_last_sub (frame F') _ (hη1.2 (Fin.last _))
    have h2 := frameAct_last_sub (frame F'') _ (hη2.2 (Fin.last _))
    rw [Xs_fvec] at h1 h2
    show _ ∈ Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹)
    rw [hXg2]
    have e : β (frameAct (frame F') (admXi D Λ F F')⁻¹ (Fin.last _)) -
        frameAct (frame F'') (admXi D Λ F F'')⁻¹ (Fin.last _) =
        β (frameAct (frame F') (admXi D Λ F F')⁻¹ (Fin.last _) - frame F' (Fin.last _)) -
        (frameAct (frame F'') (admXi D Λ F F'')⁻¹ (Fin.last _) - frame F'' (Fin.last _)) := by
      rw [map_sub, show frame F' (Fin.last _) = F'.fl.z from fvec_last _,
        show frame F'' (Fin.last _) = F''.fl.z from fvec_last _, hβz]
      abel
    rw [e]
    exact Submodule.sub_mem _ (hβX _ h1) h2
  · intro a b
    show (VS D).hT (F.fl.fvec a.castSucc) (F.fl.fvec b.castSucc) = 0
    rw [fvec_castSucc, fvec_castSucc]
    exact F.fl.e_iso a b
  · intro a b
    have ha : frameAct (frame F'') (admXi D Λ F F'')⁻¹ a.castSucc ∈ F''.fl.X := by
      have h : frameAct (frame F'') (admXi D Λ F F'')⁻¹ a.castSucc ∈
          Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) := Submodule.subset_span ⟨a, rfl⟩
      rw [hXg2] at h
      exact h
    have hb : frameAct (frame F'') (admXi D Λ F F'')⁻¹ b.castSucc ∈ F''.fl.X := by
      have h : frameAct (frame F'') (admXi D Λ F F'')⁻¹ b.castSucc ∈
          Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹) := Submodule.subset_span ⟨b, rfl⟩
      rw [hXg2] at h
      exact h
    exact hT_X_X F''.fl ha hb
  · intro y
    have hsup : UUE Λ F F' ⊔ orth (VS D) (UUE Λ F F') = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (UUE Λ F F') (orth (VS D) (UUE Λ F F'))
      rw [hGN1.2, finrank_bot] at h1
      have h2 := finrank_orth (VS D) (UUE Λ F F')
      omega
    have hy : y ∈ UUE Λ F F' ⊔ orth (VS D) (UUE Λ F F') := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 hy
    refine ⟨u, hsp1 ▸ hu, fun i => ?_⟩
    have e : y - u = w := by rw [← huw]; abel
    rw [e]
    exact (mem_orth (VS D)).1 hw _ (hsp1 ▸ Submodule.subset_span ⟨i, rfl⟩)
  · intro h
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    set v := Sum.elim F.fl.fvec (frameAct (frame F') (admXi D Λ F F')⁻¹) with hv
    set u := ∑ k, star (c k) • v k with hu
    have hpair : ∀ i, (VS D).hT u (v i) = 0 := by
      intro i
      have := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, brS, Pi.zero_apply] at this
      rw [hu, map_sum, LinearMap.sum_apply]
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_star]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have huU : u ∈ UUE Λ F F' := by
      rw [← hsp1]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have huO : u ∈ orth (VS D) (UUE Λ F F') := by
      rw [← hsp1, mem_orth_span]
      rintro _ ⟨i, rfl⟩
      rw [hT_swap, hpair i, star_zero]
    have hu0 : u = 0 := by
      have := Submodule.mem_inf.2 ⟨huU, huO⟩
      rw [hGN1.2] at this
      exact (Submodule.mem_bot _).1 this
    have hind : LinearIndependent D.host.E v := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hsp1, hGN1.1, Fintype.card_sum,
        Fintype.card_fin]
      ring
    apply hc0
    funext k
    have := Fintype.linearIndependent_iff.1 hind (fun k => star (c k)) (by rw [← hu]; exact hu0) k
    simpa using this
  · intro x1 hx1
    have hx1H : x1 ∈ Hp Λ F F' := by
      rw [Hp, ← hsp1, mem_orth_span]
      rintro _ ⟨i, rfl⟩
      exact hx1 i
    rw [← hTh] at hx1H
    obtain ⟨p, hp, rfl⟩ := hx1H
    have hm := (mem_ThPairs Λ F F' F'' β p).1 hp
    refine ⟨p.2, fun i => ?_, ?_, ?_⟩
    · have h := hm.2.1
      rw [Hp, ← hsp2, mem_orth_span] at h
      exact h _ ⟨i, rfl⟩
    · show p.1 - p.2 ∈ Xs (S := VS D) F.fl.fvec
      rw [Xs_fvec]
      exact hm.2.2.1
    · show _ ∈ Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹)
      rw [hXg2]
      exact hm.2.2.2
  · rw [rR1, rR2, rT1, rT2]
    exact hrel.1
  · rw [rT1, rT2, rO'1, rO'2]
    show _ ∈ Xs (S := VS D) F.fl.fvec
    rw [Xs_fvec]
    exact hrel.2.1
  · show _ ∈ Xs (S := VS D) (frameAct (frame F'') (admXi D Λ F F'')⁻¹)
    rw [rT1, rT2, rO1, rO2, hXg2]
    exact hrel.2.2
end Formalism.L2.SG.Pf.ScalarFramePf
