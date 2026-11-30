-- Prove2me | solution 1 for GlobalTheory.SobolevBound.sobolev_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:27.094367+00:00
-- url     : https://prove2.me/submissions/60722f1d-faec-4b8a-bd2e-359fca9a175d

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralProductExpChartAllRealPlacesLeStatement
import Definitions.hex_1e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativePropertiesStatement
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslateLeMultiplicityFundamentalStatement
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Theorems.hex_31.hex_c9.Thm_GlobalTheory_SobolevBound_gauge_pos
import Theorems.hex_41.hex_ff.Thm_GlobalTheory_SobolevBound_card_places
import Theorems.hex_65.hex_ed.Thm_GlobalTheory_SobolevBound_hs_eq_trace
import Theorems.hex_99.hex_f4.Thm_GlobalTheory_SobolevBound_onePar_spec
import Theorems.hex_37.hex_86.Thm_GlobalTheory_SobolevBound_cube_bound
import Theorems.hex_1a.hex_9c.Thm_P2M_GlobalTheory_SobolevBound_monotone__44fc5fd11ff9
import Theorems.hex_54.hex_7b.Thm_GlobalTheory_SobolevBound_le_beP
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_ca.Thm_GlobalTheory_Count_FrameMajorant_card_places
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_ExpChartExpanding_hs_eq_trace
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_14.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_stepSpan_mono
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_88.hex_f0.Thm_GlobalTheory_LieONB_exists_orthonormal_basis
import Theorems.hex_62.hex_77.Thm_GlobalTheory_RationalCount_card_places
import Theorems.hex_f1.hex_55.Thm_GlobalTheory_sobolev_iterated_one_parameter_subgroups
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SobolevBound
namespace GlobalTheory.SobolevBound
theorem _root_.solution : ∀ (B : RowsAut) (b : ℝ) (c : InfinitePlace B.I.F → ℝ) (P₀ : ℕ) (D : ℕ) (T : Fin D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund)) (Fr : Fin D → B.Hs → B.I.GA → ℂ), 8 ≤ B.I.n → 1 ≤ B.g → (B.I.n : ℝ) ^ 19 ≤ b ^ 2 → (∀ v, IsGauge (B.I.ε v) (c v)) → (∀ P, StepBoundAt B b P) → (∀ i, IsReps B (T i) (Fr i)) → (∀ i u, ‖T i u‖ = ‖u‖) → ∀ (y : B.I.GA), ∀ u ∈ VP B P₀, ‖vv B Fr u y‖ ^ 2 ≤ (6 * beP B.I.n b (P₀ + B.I.n ^ 2 * B.I.f)) ^ (B.I.n ^ 2 * B.I.f) * Real.exp B.I.f * (1 + 4 * Real.sqrt B.I.n / tau1 B.I y ^ 2) ^ (2 * (B.I.n ^ 2 * B.I.f)) * D * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal * ‖u‖ ^ 2 := by
  intro B b c P₀ D T Fr hn hg hb hc hS hR hT y u hu
  have e : Fin B.I.f ≃ InfinitePlace B.I.F := (Fintype.equivFinOfCardEq (card_places B.I)).symm
  choose E₀ hE1 hE2 _ using fun v => GlobalTheory.LieONB.exists_orthonormal_basis B.I.n (B.I.ε v)
  let E : ∀ v, Fin (B.I.n ^ 2) → gLie (B.I.ε v) := fun v i => ⟨E₀ v i, (hE1 v i).1⟩
  have h8 : (8 : ℝ) ≤ B.I.n := by exact_mod_cast hn
  set be := beP B.I.n b (P₀ + B.I.n ^ 2 * B.I.f) with hbe
  have hbe5 : 8 * (B.I.n : ℝ) ^ 5 ≤ be := le_beP hn hb _
  have hbe3 : 12 * (B.I.n : ℝ) ^ 3 ≤ be := by
    refine le_trans ?_ hbe5
    have : (B.I.n : ℝ) ^ 5 = (B.I.n : ℝ) ^ 2 * (B.I.n : ℝ) ^ 3 := by ring
    have h2 : (2 : ℝ) ≤ (B.I.n : ℝ) ^ 2 := by nlinarith
    have h3 : (0 : ℝ) ≤ (B.I.n : ℝ) ^ 3 := by positivity
    nlinarith
  have hbe0 : 0 < be := lt_of_lt_of_le (by positivity) hbe5
  have hcp : 0 ≤ ∏ v, c v := Finset.prod_nonneg fun v _ => (gauge_pos (hc v)).le
  set C := Real.exp B.I.f * (1 + 4 * Real.sqrt B.I.n / tau1 B.I y ^ 2) ^ (2 * (B.I.n ^ 2 * B.I.f)) * (∏ v, c v) /
        (B.μf (B.I.Kg B.g)).toReal with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ i, ‖Fr i u y‖ ^ 2 ≤ (6 * be) ^ (B.I.n ^ 2 * B.I.f) * C * ‖u‖ ^ 2 := by
    intro i
    have h := GlobalTheory.sobolev_iterated_one_parameter_subgroups B.I.GA B.Hs ℂ (B.I.f * B.I.n ^ 2) P₀
      (fun l => onePar B (atPlace B (e l.divNat) (E _ l.modNat))) (fun p => (VP B p : Set B.Hs))
      (fun l => dAct B (atPlace B (e l.divNat) (E _ l.modNat))) (Fr i) (1 / be) be C y (by positivity) hbe0.le hC0
      (fun l => onePar_spec B _) (fun p q h => stepSpan_mono B h)
      (fun p w hw => ⟨(hR i p w hw).1.1, fun l => ⟨(hS p).2.2.2.2.2.2 _ w hw, fun x => (hR i p w hw).2.2 _ x⟩⟩)
      (fun p hp w hw l => ?_) (fun w hw => ?_) u hu
    · rw [mul_comm B.I.f] at h
      refine h.trans ?_
      have : 2 / (1 / be) + 2 * (1 / be) * be ^ 2 = 4 * be := by field_simp; ring
      rw [this]
      gcongr
      norm_num
    · refine ((hS p).2.2.2.2.1 _ _ w hw).trans ?_
      have h1 : hs (E (e l.divNat) l.modNat).1 = 1 := by
        rw [hs_eq_trace]; simpa using hE2 (e l.divNat) l.modNat l.modNat
      rw [h1, Real.sqrt_one, one_mul]
      rw [mul_comm B.I.f] at hp
      exact mul_le_mul_of_nonneg_right (monotone₂ _ _ hp) (norm_nonneg _)
    · rw [← hT i w]
      exact cube_bound B c (1 / be) e E (by omega) hg hc hE2 (by positivity)
        (by rw [mul_one_div, div_le_one hbe0]; exact hbe3) (by rw [mul_one_div, div_le_one hbe0]; exact hbe5)
        (T i w) (Fr i w) (hR i _ w hw).1 (hR i _ w hw).2.1 y
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC]
  ring
end GlobalTheory.SobolevBound
