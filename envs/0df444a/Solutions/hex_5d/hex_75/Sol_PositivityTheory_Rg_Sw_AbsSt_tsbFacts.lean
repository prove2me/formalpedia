-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsbFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:44.125639+00:00
-- url     : https://prove2.me/submissions/564e7846-567f-485d-b8b6-cad78b43e820

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Theorems.hex_49.hex_bf.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_mR_cont
import Theorems.hex_57.hex_ad.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_first_cayley_block
import Theorems.hex_4f.hex_7b.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_second_cayley_block
import Theorems.hex_4a.hex_e5.Thm_PositivityTheory_Rg_Sw_AbsSt_continuousAt_twisted_section
import Theorems.hex_8b.hex_23.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_det_ne
import Theorems.hex_33.hex_47.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_spherical_section
import Theorems.hex_d0.hex_22.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_compact
import Theorems.hex_eb.hex_bc.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_dil_exists
import Theorems.hex_b0.hex_b0.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_dil_aZ
import Theorems.hex_90.hex_15.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_aZ_cont
import Theorems.hex_b4.hex_1c.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_det_diffAt
import Theorems.hex_df.hex_09.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_mul_diff
import Theorems.hex_90.hex_78.Thm_PositivityTheory_Rg_Sw_AbsSt_differentiable_first_cayley_block_dilation
import Theorems.hex_5a.hex_5c.Thm_PositivityTheory_Rg_Sw_AbsSt_differentiable_second_cayley_block_dilation
import Theorems.hex_d6.hex_0b.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_det_aZ_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : TSBFacts := by
  intro hD n p q e
  refine ⟨tsb_compact n, tsb_mR_cont n, continuous_spherical_section hD n p q e, tsb_dil_exists n, tsb_dil_aZ, ?_⟩
  intro X C hC
  set Φ : GR n × ℂ → M2 n := fun yz => mR yz.1 * aZ X yz.2 with hΦ
  have hΦc : Continuous Φ := ((tsb_mR_cont n).comp continuous_fst).matrix_mul ((tsb_aZ_cont X).comp continuous_snd)
  set O : Set (GR n × ℂ) := {yz | (u1 (Φ yz)).det ≠ 0 ∧ (u2 (Φ yz)).det ≠ 0} with hO
  have hOo : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_ne_fun (((continuous_first_cayley_block n).comp hΦc).matrix_det) continuous_const
    · exact isOpen_ne_fun (((continuous_second_cayley_block n).comp hΦc).matrix_det) continuous_const
  have hreal : ∀ (y : GR n) (t : ℝ), (y, (t : ℂ)) ∈ O := by
    intro y t
    obtain ⟨a, ha⟩ := tsb_dil_exists n X t
    have : Φ (y, (t : ℂ)) = mR (y * a) := by
      simp only [hΦ]; rw [← tsb_dil_aZ X t a ha]; rfl
    simp only [hO, Set.mem_setOf_eq, this]
    exact hD n (y * a)
  have tube : ∀ t : ℝ, ∃ v : Set ℂ, IsOpen v ∧ (t : ℂ) ∈ v ∧ C ×ˢ v ⊆ O := by
    intro t
    obtain ⟨u, v, -, hv, hCu, htv, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := (t : ℂ))) hOo
      (by rintro ⟨y, z⟩ ⟨-, hz⟩; simp only [Set.mem_singleton_iff] at hz; subst hz; exact hreal y t)
    exact ⟨v, hv, htv rfl, fun yz hyz => huv ⟨hCu hyz.1, hyz.2⟩⟩
  choose v hvo hvt hvC using tube
  refine ⟨⋃ t, v t, isOpen_iUnion hvo, fun t => Set.mem_iUnion.2 ⟨t, hvt t⟩, ?_, ?_⟩
  · intro yz hyz
    obtain ⟨hy, hz⟩ := hyz
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hz
    have hmem : yz ∈ O := hvC t ⟨hy, ht⟩
    have h0 : (Φ yz).det ≠ 0 := by
      simp only [hΦ]; rw [det_mul]; exact mul_ne_zero (tsb_det_ne n _) (tsb_det_aZ_ne X _)
    exact ((continuousAt_twisted_section p q e (Φ yz) h0 hmem.1 hmem.2).comp hΦc.continuousAt).continuousWithinAt
  · intro y hy z hz
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hz
    have hmem : (y, z) ∈ O := hvC t (Set.mk_mem_prod hy ht)
    have h0 : (mR y * aZ X z).det ≠ 0 := by
      rw [det_mul]; exact mul_ne_zero (tsb_det_ne n _) (tsb_det_aZ_ne X _)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold twistedScalarSection f0
    refine DifferentiableAt.mul ?_ (DifferentiableAt.mul ?_ ?_)
    · exact (tsb_det_diffAt fun i j => (tsb_mul_diff X (mR y) i j).differentiableAt).zpow (Or.inl h0)
    · exact (tsb_det_diffAt fun i j => (differentiable_first_cayley_block_dilation X (mR y) i j).differentiableAt).zpow (Or.inl hmem.1)
    · exact (tsb_det_diffAt fun i j => (differentiable_second_cayley_block_dilation X (mR y) i j).differentiableAt).zpow (Or.inl hmem.2)
end PositivityTheory.Rg.Sw.AbsSt
