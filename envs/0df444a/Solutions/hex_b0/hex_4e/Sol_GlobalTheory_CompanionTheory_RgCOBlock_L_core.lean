-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.L_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:56.426576+00:00
-- url     : https://prove2.me/submissions/807877b3-880b-4e9b-89be-35b34d7925df

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_ca.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacterStatement
import Definitions.hex_74.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansionStatement
import Definitions.hex_76.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_3a.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifferenceStatement
import Definitions.hex_83.hex_28.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegreeStatement
import Definitions.hex_a1.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundaryStatement
import Definitions.hex_bb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentationStatement
import Definitions.hex_4d.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeightStatement
import Definitions.hex_2a.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FreeAlgebraActionOnSubquotientStatement
import Definitions.hex_ca.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
import Definitions.hex_62.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SubChar
import Theorems.hex_a4.hex_51.Thm_GlobalTheory_CompanionTheory_RgCOBlock_sub_char
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_98.hex_36.Thm_GlobalTheory_T_quantum_determinant_coefficients_expansion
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
namespace GlobalTheory.CompanionTheory.RgCOBlock
theorem _root_.solution : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (t : W) (M : ℕ) (d : Fin M → ℕ)
    (B : ∀ i, Fin (d i) → Fin (d i) → Module.End ℂ W) (s : Fin M → ℂ) (n : ℕ) (χ : Fin n → ℂ) (τ : Fin M → ℂ),
    t ≠ 0 → (∀ i, GlRel (B i)) → (∀ i j, i ≠ j → ∀ p q r v, Commute (B i p q) (B j r v)) →
    (∀ Y : ℂ, (List.ofFn fun i => qdet (B i) (Y + s i)).prod = Formalism.QuantumDeterminants.capP χ Y • (1 : Module.End ℂ W)) →
    (∀ i, (∑ p, B i p p) t = τ i • t) →
    ∃ P : Fin M → ℂ[X], (∀ i, (P i).Monic ∧ (P i).natDegree = d i ∧
        (P i).nextCoeff = τ i - (d i : ℂ) * ((d i : ℂ) - 1) / 2) ∧
      ∀ Y : ℂ, ∏ i, (P i).eval (Y + s i) = Formalism.QuantumDeterminants.capP χ Y := by
  classical
  intro W _ _ t M d B s n χ τ ht hGl hCm hcap htr
  obtain ⟨c, c1, c2, c3, c4⟩ := GlobalTheory.T.quantum_determinant_coefficients_expansion W M d B hGl hCm
  let S : Finset (Module.End ℂ W) := univ.biUnion fun i => (range (d i + 1)).image (c i)
  have hS : ∀ x ∈ (S : Set (Module.End ℂ W)), ∃ i j, x = c i j := fun x hx => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact ⟨i, j, rfl⟩
  have hmemS : ∀ i j, j ≤ d i → c i j ∈ Algebra.adjoin ℂ (S : Set (Module.End ℂ W)) := fun i j hj =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (mem_biUnion.2 ⟨i, mem_univ _,
      mem_image.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩))
  set R := Algebra.adjoin ℂ (S : Set (Module.End ℂ W)) with hR
  have hcomm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x := by
    letI := Algebra.adjoinCommRingOfComm ℂ (s := (S : Set (Module.End ℂ W))) (fun a ha b hb => by
      obtain ⟨i, j, rfl⟩ := hS a ha
      obtain ⟨k, l, rfl⟩ := hS b hb
      exact c4 i k j l)
    intro x hx y hy
    exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : R) ⟨y, hy⟩)
  obtain ⟨f, f1, f2, f3, f4⟩ := sub_char R hcomm ⟨S, rfl⟩ t ht
  have fsum : ∀ (A : Finset ℕ) (g : ℕ → Module.End ℂ W), (∀ j ∈ A, g j ∈ R) → (∑ j ∈ A, g j) ∈ R ∧
      f (∑ j ∈ A, g j) = ∑ j ∈ A, f (g j) := by
    intro A g
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have h0 := (f3 1 R.one_mem 0)
      simp only [zero_smul, zero_mul] at h0
      rw [sum_empty, sum_empty]; exact ⟨R.zero_mem, h0⟩
    | insert a A ha ih =>
      intro hg
      obtain ⟨i1, i2⟩ := ih fun j hj => hg j (mem_insert_of_mem hj)
      rw [sum_insert ha, sum_insert ha]
      refine ⟨R.add_mem (hg a (mem_insert_self _ _)) i1, ?_⟩
      rw [(f2 _ (hg a (mem_insert_self _ _)) _ i1).1, i2]
  let a : Fin M → ℕ → ℂ := fun i j => f (c i j)
  let P : Fin M → ℂ[X] := fun i => X ^ d i + ∑ j ∈ range (d i), C (a i j) * X ^ j
  have hdeg : ∀ i, (∑ j ∈ range (d i), C (a i j) * X ^ j : ℂ[X]).degree < (d i : WithBot ℕ) := fun i => by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : m ≠ j := by have := Finset.mem_range.1 hj; omega
    simp [this]
  have hmon : ∀ i, (P i).Monic := fun i => monic_X_pow_add (hdeg i)
  have hnd : ∀ i, (P i).natDegree = d i := fun i => by
    have : (P i).degree = (d i : WithBot ℕ) := by
      simp only [P]
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg i), degree_X_pow]
    exact natDegree_eq_of_degree_eq_some this
  have hval : ∀ i (u : ℂ), qdet (B i) u ∈ R ∧ f (qdet (B i) u) = (P i).eval u := fun i u => by
    have hg : ∀ j ∈ range (d i + 1), u ^ j • c i j ∈ R := fun j hj =>
      R.smul_mem (hmemS i j (Nat.lt_succ_iff.1 (mem_range.1 hj))) _
    obtain ⟨m1, m2⟩ := fsum (range (d i + 1)) (fun j => u ^ j • c i j) hg
    rw [c2 i u]
    refine ⟨m1, ?_⟩
    rw [m2, sum_range_succ]
    simp only [P, eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C]
    rw [add_comm]
    congr 1
    · rw [f3 _ (hmemS i _ le_rfl), c1, f1, mul_one]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [f3 _ (hmemS i j (Finset.mem_range.1 hj).le), mul_comm]
  have hlist : ∀ l : List (Module.End ℂ W), (∀ x ∈ l, x ∈ R) → l.prod ∈ R ∧ f l.prod = (l.map f).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨by simpa using R.one_mem, by simpa using f1⟩
    | cons x l ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x List.mem_cons_self
      rw [List.prod_cons, List.map_cons, List.prod_cons]
      exact ⟨R.mul_mem hx i1, by rw [(f2 _ hx _ i1).2, i2]⟩
  refine ⟨P, fun i => ⟨hmon i, hnd i, ?_⟩, fun Y => ?_⟩
  · by_cases hd : d i = 0
    · have h0 : (∑ p, B i p p) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        exact absurd p.2 (by omega)
      have : τ i = 0 := by
        have := htr i
        rw [h0, LinearMap.zero_apply] at this
        exact (smul_eq_zero.1 this.symm).resolve_right ht
      have hn0 : (P i).nextCoeff = 0 := by
        rw [Polynomial.nextCoeff, if_pos ((hnd i).trans hd)]
      rw [hn0, this, hd]
      simp
    · have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 hd
      rw [nextCoeff_of_natDegree_pos (by rw [hnd i]; omega), hnd i]
      have hco : (P i).coeff (d i - 1) = a i (d i - 1) := by
        simp only [P, coeff_add, coeff_X_pow, finset_sum_coeff, coeff_C_mul]
        rw [if_neg (by omega), zero_add, Finset.sum_eq_single (d i - 1)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (mem_range.2 (by omega)) h
      rw [hco]
      refine f4 _ (hmemS i _ (by omega)) _ ?_
      rw [c3 i h1, LinearMap.sub_apply, htr i, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
  · have e := hlist (List.ofFn fun i => qdet (B i) (Y + s i)) (fun x hx => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (hval i _).1)
    rw [hcap Y] at e
    have e2 : f (Formalism.QuantumDeterminants.capP χ Y • (1 : Module.End ℂ W)) = Formalism.QuantumDeterminants.capP χ Y := by
      rw [f3 _ R.one_mem, f1, mul_one]
    rw [e2, List.map_ofFn, List.prod_ofFn] at e
    rw [e.2]
    exact Finset.prod_congr rfl fun i _ => by simp only [Function.comp]; exact (hval i _).2.symm
end GlobalTheory.CompanionTheory.RgCOBlock
