-- Prove2me | solution 1 for WlocSk.PtD.pt_decay_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:32.541629+00:00
-- url     : https://prove2.me/submissions/25cee6c1-9520-43a2-afde-32e4e806698e

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_fc.hex_86.Thm_WlocSk_PtD_opn_continuous
import Theorems.hex_52.hex_67.Thm_WlocSk_PtD_opn_inv_le
import Theorems.hex_28.hex_a7.Thm_WlocSk_PtD_opn_le_mul_inv
import Theorems.hex_f8.hex_e4.Thm_WlocSk_PtD_nilradical_half_sum_nonneg
import Theorems.hex_69.hex_93.Thm_WlocSk_PtD_lint_lmul
import Theorems.hex_34.hex_58.Thm_WlocSk_PtD_coef_reprod
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace WlocSk.PtD
theorem _root_.solution (hσ : IsURepOn (Gr k r) σ) {μ : Measure (Mt k r)}
    (hinv : ∀ s ∈ Gr k r, μ.map (lmulM s) = μ) {w : H}
    {α : Mat k r → ℂ} {Ω : Set (Mat k r)} {a : ℝ} (hΩ : IsCompact Ω) (hΩG : Ω ⊆ Gr k r)
    (hsupp : ∀ y, α y ≠ 0 → y ∈ Ω) (hbd : ∀ y, ‖α y‖ ≤ a)
    (hint : Integrable (fun g : Mt k r => α (Matrix.of g) • σ (Matrix.of g) w) μ)
    (hrep : ∫ g, α (Matrix.of g) • σ (Matrix.of g) w ∂μ = w) (u : H) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ y ∈ Gr k r,
      ‖⟪u, σ y w⟫_ℂ‖ₑ * ENNReal.ofReal (opn y ^ N1H k r) ≤
        K * ∫⁻ g, ‖⟪u, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) ∂μ := by
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn (opn_continuous (k := k) (r := r)).continuousOn
  set M := opn (Hpk k r) * opn (Hpk k r) * max B 0 with hMdef
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (opn_nonneg _) (opn_nonneg _)) (le_max_right _ _)
  have hMt : ∀ t ∈ Ω, opn t⁻¹ ≤ M := by
    intro t ht
    refine (opn_inv_le (hΩG ht)).trans ?_
    have : opn t ≤ max B 0 := le_max_of_le_left ((Real.le_norm_self _).trans (hB t ht))
    rw [hMdef]
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (opn_nonneg _) (opn_nonneg _))
  have ha : 0 ≤ a := (norm_nonneg _).trans (hbd 0)
  have hN := nilradical_half_sum_nonneg (k := k) (r := r)
  refine ⟨ENNReal.ofReal (a * M ^ N1H k r), ENNReal.ofReal_ne_top, fun y hy => ?_⟩
  rw [coef_reprod hσ hΩG hsupp hint hrep u hy]
  set F : Mt k r → ℝ≥0∞ := fun g =>
    ‖⟪u, σ (Matrix.of g) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn (Matrix.of g) ^ N1H k r) with hF
  calc ‖∫ t, α (Matrix.of t) * ⟪u, σ (y * Matrix.of t) w⟫_ℂ ∂μ‖ₑ * ENNReal.ofReal (opn y ^ N1H k r)
      ≤ (∫⁻ t, ‖α (Matrix.of t) * ⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ₑ ∂μ) *
          ENNReal.ofReal (opn y ^ N1H k r) := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t, ‖α (Matrix.of t) * ⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ₑ *
          ENNReal.ofReal (opn y ^ N1H k r) ∂μ :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t, ENNReal.ofReal (a * M ^ N1H k r) * F (lmulM y t) ∂μ := by
        apply lintegral_mono
        intro t
        show ‖α (Matrix.of t) * ⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ₑ * ENNReal.ofReal (opn y ^ N1H k r) ≤
          ENNReal.ofReal (a * M ^ N1H k r) * (‖⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ₑ *
            ENNReal.ofReal (opn (y * Matrix.of t) ^ N1H k r))
        by_cases hα : α (Matrix.of t) = 0
        · simp [hα]
        · have htΩ := hsupp _ hα
          have ht := hΩG htΩ
          have h1 : opn y ^ N1H k r ≤ opn (y * Matrix.of t) ^ N1H k r * M ^ N1H k r := by
            rw [← Real.mul_rpow (opn_nonneg _) hM]
            refine Real.rpow_le_rpow (opn_nonneg _) ?_ hN
            exact (opn_le_mul_inv y ht).trans
              (mul_le_mul_of_nonneg_left (hMt _ htΩ) (opn_nonneg _))
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul]
          calc ‖α (Matrix.of t)‖ * ‖⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ * opn y ^ N1H k r
              ≤ a * ‖⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ *
                  (opn (y * Matrix.of t) ^ N1H k r * M ^ N1H k r) := by
                exact mul_le_mul (mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _)) h1
                  (Real.rpow_nonneg (opn_nonneg _) _) (mul_nonneg ha (norm_nonneg _))
            _ = a * M ^ N1H k r * (‖⟪u, σ (y * Matrix.of t) w⟫_ℂ‖ *
                  opn (y * Matrix.of t) ^ N1H k r) := by ring
    _ = ENNReal.ofReal (a * M ^ N1H k r) * ∫⁻ t, F t ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_lmul hy (hinv y hy)]
end WlocSk.PtD
