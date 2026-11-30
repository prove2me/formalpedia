-- Prove2me | solution 1 for GlobalTheory.UnipApprox.strong_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:53.711286+00:00
-- url     : https://prove2.me/submissions/bb699a3b-c7e3-418b-9485-291b96f34a5a

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_UnipApprox_Cond_mul
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_UnipApprox_Cond_inv
import Theorems.hex_80.hex_b3.Thm_P2M_GlobalTheory_UnipApprox_exists_param__32afeb150e0a
import Theorems.hex_8c.hex_61.Thm_GlobalTheory_UnipApprox_adj_mul
import Theorems.hex_98.hex_f6.Thm_GlobalTheory_UnipApprox_map_adj
import Theorems.hex_c7.hex_8e.Thm_GlobalTheory_UnipApprox_continuous_adj
import Theorems.hex_3a.hex_7d.Thm_GlobalTheory_UnipApprox_exists_idem_mat
import Theorems.hex_25.hex_df.Thm_GlobalTheory_UnipApprox_inc_star
import Theorems.hex_fd.hex_4a.Thm_GlobalTheory_UnipApprox_incM_injective
import Theorems.hex_3e.hex_0a.Thm_GlobalTheory_UnipApprox_diag_injective
import Theorems.hex_80.hex_ac.Thm_GlobalTheory_UnipApprox_diag_adj
import Theorems.hex_d9.hex_1f.Thm_GlobalTheory_UnipApprox_adjA_mul
import Theorems.hex_06.hex_e0.Thm_GlobalTheory_UnipApprox_adjF_adjF
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_UnipApprox_adjA_adjA
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_UnipApprox_cond_iff
import Theorems.hex_df.hex_7d.Thm_GlobalTheory_UnipApprox_toMA_injective
import Theorems.hex_c6.hex_dd.Thm_GlobalTheory_UnipApprox_toMA_ofMA
import Theorems.hex_74.hex_10.Thm_GlobalTheory_UnipApprox_mem_NA_iff
import Theorems.hex_07.hex_53.Thm_GlobalTheory_UnipApprox_exists_rat
import Theorems.hex_ed.hex_b8.Thm_GlobalTheory_UnipApprox_exists_top
import Theorems.hex_95.hex_1d.Thm_GlobalTheory_UnipApprox_exists_sub_mem_nhds
import Theorems.hex_57.hex_d1.Thm_GlobalTheory_UnipApprox_exists_compact_MA
import Theorems.hex_ff.hex_e4.Thm_GlobalTheory_UnipApprox_continuous_adjA
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_UnipApprox_continuous_toMA
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_UnipApprox_continuous_ofMA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
namespace GlobalTheory.UnipApprox
theorem _root_.solution : ∀ (I : AutInst) (W : Submodule I.E (Fin I.n → I.E)), I.IsIsot W → (∃ N : Subgroup I.GA, (N : Set I.GA) = I.NA W) ∧ IsClosed (I.NA W) ∧ (∀ m ∈ I.NA W, ((m.1, 1) : I.GA) ∈ I.NA W ∧ ((1, m.2) : I.GA) ∈ I.NA W) ∧ (∀ U : Set I.Gf, U ∈ nhds (1 : I.Gf) → ∀ m ∈ I.NA W, ∃ γ ∈ I.GFset ∩ I.NA W, (γ⁻¹ * m).2 ∈ U) ∧ ∃ Cp : Set I.GA, IsCompact Cp ∧ Cp ⊆ I.NA W ∧ ∀ m ∈ I.NA W, ∃ γ ∈ I.GFset ∩ I.NA W, γ⁻¹ * m ∈ Cp := by
  intro I W hW
  obtain ⟨t, hr, h2, hc, hσ, h0, hind⟩ := exists_top I
  obtain ⟨e, he, h13, h31, heW⟩ := exists_idem_mat (K := I.J⁻¹) (fun a => star_star a) I.J_herm (mul_inv_J I) W hW.2
  have hN := mem_NA_iff he heW
  have hone : (1 : I.GA) ∈ I.NA W := by
    rw [hN, map_one]
    exact ⟨by rw [GlobalTheory.TwoStepUnipotent.st_one (adjA_mul I) (adjA_adjA I), mul_one], by simp, by simp⟩
  have hh : (2⁻¹ : I.E) • (1 : Matrix (Fin I.n) (Fin I.n) I.E) + (2⁻¹ : I.E) • 1 = 1 := by
    rw [← add_smul]; norm_num
  have hcen : ∀ {A : Type} [CommRing A] (ι : I.E →+* A) (x : Matrix (Fin I.n) (Fin I.n) A),
      ι.mapMatrix ((2⁻¹ : I.E) • 1) * x = x * ι.mapMatrix ((2⁻¹ : I.E) • 1) := by
    intro A _ ι x
    have : ι.mapMatrix ((2⁻¹ : I.E) • (1 : Matrix (Fin I.n) (Fin I.n) I.E)) = ι 2⁻¹ • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨⟨⟨⟨⟨I.NA W, fun {a b} ha hb => ?_⟩, hone⟩, fun {a} ha => ?_⟩, rfl⟩, ?_,
    fun m hm => ⟨⟨hm.1, hone.2⟩, ⟨hone.1, hm.2⟩⟩, fun V hV m hm => ?_, ?_⟩
  · rw [hN, map_mul]
    exact ((hN a).1 ha).mul (adjA_mul I) ((hN b).1 hb)
  · exact (hN _).2 (Cond.inv (g := (toMA I).toHomUnits a) (adjA_adjA I) ((hN a).1 ha))
  · have c1 := continuous_toMA I hind
    have c2 := continuous_adjA I hσ
    rw [show I.NA W = _ from Set.ext hN]
    exact (isClosed_eq ((c2.comp c1).mul c1) continuous_const).inter
      ((isClosed_eq ((c1.sub continuous_const).mul continuous_const) continuous_const).inter
        (isClosed_eq ((continuous_const.mul (c1.sub continuous_const)).mul continuous_const) continuous_const))
  · obtain ⟨U, u1, u2, -, u4⟩ := exists_param' (adjF I) (adjE I) (inc I).mapMatrix (incM_injective I)
      (map_adj _ (inc_star I) _ _) e _ (continuous_adj hσ _ _) (adj_mul (mul_inv_J_map I _)) (adjF_adjF I)
      he h13 h31 hh (hcen _)
    rw [hind.nhds_eq_comap, mem_comap] at hV
    obtain ⟨V', hV', hVV⟩ := hV
    have h1 : U ⁻¹' V' ∈ 𝓝 (0, 0) := u1.continuousAt.preimage_mem_nhds (by rw [show U (0, 0) = 1 from u2]; exact hV')
    obtain ⟨K₁, k1, K₂, k2, hK⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨γ, g1, p, hp, g2⟩ := u4 (K₁ ∩ K₂) (exists_sub_mem_nhds I hc h0 (inter_mem k1 k2)) m.2.1
      ((cond_iff I _ _).1 ((hN m).1 hm)).2
    obtain ⟨x, hx, hx'⟩ := exists_rat he heW γ g1
    refine ⟨x, hx, hVV ?_⟩
    have h3 : U p ∈ V' := hK ⟨hp.1.1, hp.2.2⟩
    have h4 : I.fmat (x⁻¹).2 = γ.val.map (inc I) := congrArg Prod.snd hx'
    have h5 : U p = (x⁻¹ * m).2.1 := g2.trans (Units.ext (congrArg (· * I.fmat m.2) h4.symm))
    rwa [h5] at h3
  · obtain ⟨U, u1, -, u3, u4⟩ := exists_param' (adjA I) (adjE I) (diag I) (diag_injective I)
      (diag_adj I) e _ (continuous_adjA I hσ) (adjA_mul I) (adjA_adjA I)
      he h13 h31 hh fun x => Prod.ext (funext fun v => hcen (I.φ v) _) (hcen (inc I) _)
    obtain ⟨K, hK, hK'⟩ := exists_compact_MA I hc
    refine ⟨(fun p => ofMA I (U p) (u3 p).1) '' (K ×ˢ K),
      (hK.prod hK).image (continuous_ofMA I hind u1 fun p => (u3 p).1), ?_, fun m hm => ?_⟩
    · rintro _ ⟨p, -, rfl⟩
      rw [hN, toMA_ofMA]
      exact u3 p
    · obtain ⟨γ, g1, p, hp, g2⟩ := u4 K hK' ((toMA I).toHomUnits m) ((hN m).1 hm)
      obtain ⟨x, hx, hx'⟩ := exists_rat he heW γ g1
      refine ⟨x, hx, p, hp, toMA_injective I ?_⟩
      rw [toMA_ofMA, map_mul, hx', g2]
      rfl
end GlobalTheory.UnipApprox
