-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.siegel_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:40.600486+00:00
-- url     : https://prove2.me/submissions/46300ff9-8e9b-4d5e-b2d3-40f71e53f025

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_6a.hex_1c.Thm_PositivityTheory_ThKEnd_Two_pI_cont
import Theorems.hex_3c.hex_85.Thm_PositivityTheory_ThKEnd_Two_pF_cont
import Theorems.hex_99.hex_f5.Thm_PositivityTheory_ThKEnd_Two_norm_emb
import Theorems.hex_16.hex_dc.Thm_PositivityTheory_ThKEnd_Two_ball_cpt
import Theorems.hex_4d.hex_87.Thm_PositivityTheory_ThKEnd_Two_norm_half
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_97.Thm_GlobalTheory_CompanionTheory_Classical_siegelSetsSL2Adelic_tie
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_4a.hex_d7.Thm_PositivityTheory_ThKEnd_Two_box
import Theorems.hex_d6.hex_e8.Thm_PositivityTheory_ThKEnd_Two_dia_val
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
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution {u : (AdeleRing (𝓞 K) K)ˣ} (hu : 2 * pI K (u⁻¹).1 = 1) (hu' : pF K (u⁻¹).1 = 1) :
    ∃ Ω : Set SL(2, AdeleRing (𝓞 K) K), IsCompact Ω ∧ ∀ g, ∃ γ ∈ (Matrix.SpecialLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))).range,
      ∃ k : ℕ, ∃ κ ∈ Ω, γ * g = dia u ^ k * κ := by
  obtain ⟨Ω, K₀, t₀, h1, h2, h3, h4, h5⟩ := GlobalTheory.CompanionTheory.Classical.siegelSetsSL2Adelic_tie K
  have hC : IsCompact (⋃ i, ⋃ j, (fun z : SL(2, AdeleRing (𝓞 K) K) => z.1 i j) '' Ω) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => h1.image (continuous_subtype_val.matrix_elem i j)
  obtain ⟨r, hr⟩ := hC.exists_bound_of_continuousOn (pI_cont K).continuousOn
  refine ⟨_, ((box fun _ _ => ball_cpt r _ (hC.image (pF_cont K))).mul
    (box fun _ _ => ball_cpt (2 * t₀ + t₀⁻¹) {0, 1} (Set.toFinite _).isCompact)).mul h3, fun g => ?_⟩
  obtain ⟨γ, a1, p, a2, t, a3, a, a', a4, k, a5, a6⟩ := h5 g
  obtain ⟨j, b1, b2⟩ := exists_nat_pow_near ((one_le_div h4).2 a3) one_lt_two
  rw [le_div_iff₀ h4] at b1
  rw [div_lt_iff₀ h4, pow_succ] at b2
  have t0 : 0 < t := h4.trans_le a3
  let A : (AdeleRing (𝓞 K) K)ˣ := ⟨Formalism.D.adeleOfParts K a 1, Formalism.D.adeleOfParts K a' 1,
    Prod.ext (funext fun w => (a4 w).1) (mul_one _), Prod.ext (funext fun w => (mul_comm _ _).trans (a4 w).1) (mul_one _)⟩
  have e : γ * g = p * dia A * k := Subtype.ext a6
  have n1 : ∀ w, ‖pI K ((u ^ j)⁻¹).1 w‖ = (2 ^ j)⁻¹ := fun w => by
    rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow, Pi.pow_apply, norm_pow, norm_half hu, one_div, inv_pow]
  have n2 : pF K ((u ^ j)⁻¹).1 = 1 := by rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow, hu', one_pow]
  have n3 : ∀ w, ‖pI K A.1 w‖ = t := fun w => by
    rw [← norm_emb, show pI K A.1 w = a w from rfl, (a4 w).2, Complex.norm_real, Real.norm_of_nonneg t0.le]
  have n4 : ∀ (v : (AdeleRing (𝓞 K) K)ˣ) w, ‖pI K (v⁻¹).1 w‖ = ‖pI K v.1 w‖⁻¹ := fun v w => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← norm_mul, ← Pi.mul_apply, ← map_mul, Units.inv_mul, map_one, Pi.one_apply, norm_one]
  have n5 : ∀ w, ‖pI K ((u ^ j)⁻¹ * A).1 w‖ = t / 2 ^ j := fun w => by
    rw [Units.val_mul, map_mul, Pi.mul_apply, norm_mul, n1, n3, div_eq_inv_mul]
  have n6 : pF K ((u ^ j)⁻¹ * A).1 = 1 := by rw [Units.val_mul, map_mul, n2, one_mul]; rfl
  have n7 : pF K (((u ^ j)⁻¹ * A)⁻¹).1 = 1 := by
    rw [← one_mul (pF K _), ← n6, ← map_mul, Units.mul_inv, map_one, n6]
  have p2 : (0 : ℝ) < 2 ^ j := by positivity
  have m : ∀ i l, ‖pI K (p.1 i l)‖ ≤ r ∧ pF K (p.1 i l) ∈ pF K '' ⋃ i, ⋃ j, (fun z : SL(2, AdeleRing (𝓞 K) K) => z.1 i j) '' Ω :=
    fun i l => ⟨hr _ (Set.mem_iUnion₂.2 ⟨i, l, p, a2, rfl⟩), _, Set.mem_iUnion₂.2 ⟨i, l, p, a2, rfl⟩, rfl⟩
  refine ⟨γ, a1, j, dia (u ^ j)⁻¹ * p * dia (u ^ j) * dia ((u ^ j)⁻¹ * A) * k,
    Set.mul_mem_mul (Set.mul_mem_mul (fun i l => ?_) fun i l => ?_) a5, by simp only [e, map_mul, map_inv, map_pow]; group⟩
  · have c : (dia (u ^ j)⁻¹ * p * dia (u ^ j)).1 = !![p.1 0 0, ((u ^ j)⁻¹).1 * (((u ^ j)⁻¹).1 * p.1 0 1); p.1 1 0, p.1 1 1] := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, dia_val, dia_val, Matrix.eta_fin_two p.1,
        Matrix.mul_fin_two, Matrix.mul_fin_two, inv_inv]
      have z : p.1 1 0 = 0 := h2 p a2
      generalize u ^ j = v
      simp only [z, mul_zero, zero_mul, add_zero, zero_add, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [mul_right_comm, Units.inv_mul, one_mul, mul_right_comm v.1, Units.mul_inv, one_mul, mul_right_comm, mul_assoc]
    rw [c]
    fin_cases i <;> fin_cases l
    · exact m 0 0
    · refine ⟨le_trans ?_ (m 0 1).1, ?_⟩
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => le_trans ?_ (norm_le_pi_norm _ w)
        change ‖pI K (_ * (_ * p.1 0 1)) w‖ ≤ _
        rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul, n1]
        have : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        exact (mul_le_of_le_one_left (by positivity) this).trans (mul_le_of_le_one_left (by positivity) this)
      · change pF K (_ * (_ * p.1 0 1)) ∈ _
        rw [map_mul, map_mul, n2, one_mul, one_mul]
        exact (m 0 1).2
    · exact m 1 0
    · exact m 1 1
  · have q0 : 0 ≤ 2 * t₀ + t₀⁻¹ := by positivity
    have q1 : 0 < t₀⁻¹ := by positivity
    rw [dia_val]
    fin_cases i <;> fin_cases l
    · refine ⟨(pi_norm_le_iff_of_nonneg q0).2 fun w => (n5 w).trans_le ?_, Or.inr n6⟩
      exact ((div_le_iff₀ p2).2 (by linarith)).trans (le_add_of_nonneg_right q1.le)
    · exact ⟨by simpa using q0, Or.inl (map_zero _)⟩
    · exact ⟨by simpa using q0, Or.inl (map_zero _)⟩
    · refine ⟨(pi_norm_le_iff_of_nonneg q0).2 fun w => ((n4 _ w).trans (congrArg _ (n5 w))).trans_le ?_, Or.inr n7⟩
      exact (inv_anti₀ h4 ((le_div_iff₀ p2).2 (by linarith))).trans (le_add_of_nonneg_left (by positivity))
end PositivityTheory.ThKEnd.Two
