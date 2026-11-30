-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLawVariation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:29:10.64791+00:00
-- url     : https://prove2.me/submissions/853c406c-0e66-45ac-9c63-66c6f89f3d22

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_95.hex_02.Thm_Formalism_MainNotions_StandardLattice_factorial_product_pos
import Theorems.hex_fc.hex_83.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_pos_of_strictAnti
import Theorems.hex_c3.hex_64.Thm_Formalism_MainNotions_StandardLattice_column_param_strictAnti
import Theorems.hex_70.hex_4d.Thm_Formalism_MainNotions_StandardLattice_log_vandermonde_variation_le
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 C : ℝ) (hC : 16 ≤ C) : VandermondeVariationBound D sc C0 C := by
  intro Δ w hB
  have hk := D.R.k_ge
  have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log D.R.k := Real.log_nonneg (by linarith)
  have hf : (0 : ℝ) < D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  refine ⟨fun u u' ρ => le_trans (log_vandermonde_variation_le D sc C0 Δ w hB u u' ρ) (by gcongr), fun u u' => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hlog)
  have hP : ∀ u : D.what₂.Word, 0 < ∏ ρ, dimV (uColR D u ρ) :=
    fun u => Finset.prod_pos fun ρ _ => dim_weyl_pos_of_strictAnti _ (column_param_strictAnti D u ρ)
  have hlogP : ∀ u : D.what₂.Word, Real.log (∏ ρ, dimV (uColR D u ρ)) =
      ∑ ρ, (Real.log (vand (uColR D u ρ)) - Real.log (facProd D.R.k)) := by
    intro u
    rw [Real.log_prod (fun ρ _ => (dim_weyl_pos_of_strictAnti _ (column_param_strictAnti D u ρ)).ne')]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    unfold dimV
    rw [Real.log_div ?_ (factorial_product_pos _).ne']
    exact (Finset.prod_pos fun a _ => Finset.prod_pos fun b hb =>
      sub_pos.2 (column_param_strictAnti D u ρ (Finset.mem_filter.1 hb).2)).ne'
  have hX : ∀ u : D.what₂.Word, logXuD D u = (1 / ((D.R.f : ℝ) * D.R.k)) *
      Real.log (DstarD D / (massI D D.R.k * idxPi D (D.host.g 0) (D.host.g 1)) / ∏ ρ, dimV (uColR D u ρ)) := by
    intro u
    unfold logXuD logXu duStarU duStarP
    rw [div_mul_eq_div_div (DstarD D)]
  rw [hX, hX, ← mul_sub]
  by_cases ha : DstarD D / (massI D D.R.k * idxPi D (D.host.g 0) (D.host.g 1)) = 0
  · rw [ha]; simp; positivity
  · rw [Real.log_div ha (hP u).ne', Real.log_div ha (hP u').ne', hlogP, hlogP]
    have e : ∀ A : ℝ, A - ∑ ρ, (Real.log (vand (uColR D u ρ)) - Real.log (facProd D.R.k)) -
        (A - ∑ ρ, (Real.log (vand (uColR D u' ρ)) - Real.log (facProd D.R.k))) =
        ∑ ρ, (Real.log (vand (uColR D u' ρ)) - Real.log (vand (uColR D u ρ))) := by
      intro A
      simp only [Finset.sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hs : |∑ ρ, (Real.log (vand (uColR D u' ρ)) - Real.log (vand (uColR D u ρ)))| ≤
        (D.R.f : ℝ) * (16 * D.R.k * Real.log D.R.k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun ρ _ => log_vandermonde_variation_le D sc C0 Δ w hB u' u ρ) ?_
      rw [Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul]
    calc 1 / ((D.R.f : ℝ) * D.R.k) * |∑ ρ, (Real.log (vand (uColR D u' ρ)) - Real.log (vand (uColR D u ρ)))|
        ≤ 1 / ((D.R.f : ℝ) * D.R.k) * ((D.R.f : ℝ) * (16 * D.R.k * Real.log D.R.k)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 16 * Real.log D.R.k := by field_simp
end Formalism.MainNotions.StandardLattice
