-- Prove2me | solution 1 for GlobalTheory.CartanInt.const_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:00:04.541871+00:00
-- url     : https://prove2.me/submissions/00cf75b9-aaa3-4097-a1a5-01bdc5301336

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsInvInvariantOfRight
import Definitions.hex_8c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValuesStatement
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPowStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNormStatement
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULeStatement
import Definitions.hex_a5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOneStatement
import Definitions.hex_66.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonalStatement
import Definitions.hex_5d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMatStatement
import Definitions.hex_9b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsometricChartBlockHermitianStatement
import Definitions.hex_68.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantMeasureLowerBoundOfChartStatement
import Definitions.hex_2d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshConstNumericalBoundStatement
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixEntryNormSumUpperRightBlockElementPLe
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_CartanInt_continuous_matrixEntryNormSum_unitaryPQ_sub_one
import Theorems.hex_d7.hex_92.Thm_GlobalTheory_CartanInt_measure_ball_K
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_CartanInt_weightAbsEntrySum_nonneg
import Theorems.hex_fe.hex_7e.Thm_GlobalTheory_CartanInt_l1_add_le
import Theorems.hex_c7.hex_5b.Thm_GlobalTheory_CartanInt_matrixEntryAbsSum_mul_le
import Theorems.hex_c2.hex_23.Thm_GlobalTheory_CartanInt_matrixEntryNormSum_upperRightBlockElement_le
import Theorems.hex_3c.hex_31.Thm_GlobalTheory_CartanInt_volume_polydisc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_CartanInt_mat_eP
import Theorems.hex_09.hex_ac.Thm_GlobalTheory_CartanInt_one_le_polJ
import Theorems.hex_19.hex_de.Thm_GlobalTheory_T_exists_radius_exp_sub_one_le_and_exists_log
import Theorems.hex_ff.hex_67.Thm_GlobalTheory_T_lam_ballU_le_ofReal_pow
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CartanInt
variable {p q : ℕ}
namespace GlobalTheory.CartanInt
theorem _root_.solution (m mK : Measure (UpqT p q)) (hm : Formalism.IndefR.Lev.IsMinf m) (c : ℝ) (hc : 0 < c)
    (hprob : IsProbabilityMeasure mK) (hK0 : mK (Kc p q)ᶜ = 0)
    (hleft : ∀ k ∈ Kc p q, Measure.map (fun x => k * x) mK = mK)
    (hf : ∀ f : UpqT p q → ENNReal, Measurable f → ∫⁻ g, f g ∂m = ENNReal.ofReal c *
      ∫⁻ B : Fin p → Fin q → ℂ, (∫⁻ k, f (k * eP B) ∂mK) * ENNReal.ofReal (polJ (pY B))) :
    c ≤ (18 / 5 * max 1 (3 / 2 * ((p + q : ℕ) : ℝ) ^ 2) / ((p + q : ℕ) : ℝ)) ^ ((p + q) ^ 2) *
      (9 / 2) ^ (p ^ 2 + q ^ 2) / Real.pi ^ (p * q) := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc p q
  obtain ⟨-, lam, hlam, ht⟩ := hm
  obtain ⟨ρ, hρ, hexp, hlog⟩ := GlobalTheory.T.exists_radius_exp_sub_one_le_and_exists_log p q
  set a : ℝ := ((p + q : ℕ) : ℝ) with ha
  set w : ℝ := max 1 (3 / 2 * a ^ 2) with hw
  have hw1 : 1 ≤ w := le_max_left _ _
  have hw2 : 3 / 2 * a ^ 2 ≤ w := le_max_right _ _
  have hw0 : 0 < w := by linarith
  have hpos : ∀ x : ℝ, 0 < x → 0 < (x / a) ^ ((p + q) ^ 2) := by
    intro x hx
    rcases Nat.eq_zero_or_pos (p + q) with h | h
    · rw [h]; simp
    · have : 0 < a := by rw [ha]; exact_mod_cast h
      positivity
  set Q : ℝ := (18 / 5 * w / a) ^ ((p + q) ^ 2) * (9 / 2) ^ (p ^ 2 + q ^ 2) / Real.pi ^ (p * q) with hQ
  have hQ0 : 0 < Q := by
    have := hpos (18 / 5 * w) (by positivity)
    have := Real.pi_pos
    positivity
  have hN : a ^ 2 = ((p ^ 2 + q ^ 2 : ℕ) : ℝ) + 2 * ((p * q : ℕ) : ℝ) := by rw [ha]; push_cast; ring
  have hd0 : (0 : ℝ) ≤ ((p ^ 2 + q ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ ((p * q : ℕ) : ℝ) := Nat.cast_nonneg _
  have main : ENNReal.ofReal (c / Q) ≤ Formalism.L2.Theta.minfDensity (p + q) := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (show (0 : ℝ) < 1 / 20 by norm_num))] with r hr
    obtain ⟨hr0, hr⟩ := hr
    rw [lt_min_iff] at hr
    set δ := r / w with hδ
    have hδ0 : 0 < δ := div_pos hr0 hw0
    have hr' : r = w * δ := by rw [hδ]; field_simp
    have hδr : δ ≤ r := div_le_self hr0.le hw1
    have hNδ : 3 / 2 * a ^ 2 * δ ≤ r := by rw [hr']; gcongr
    set E := {g : UpqT p q | ∃ X ∈ ballU p q r, UpqT.mat g = NormedSpace.exp (X : Mat p q)} with hE
    set U := {k : UpqT p q | l1 (UpqT.mat k - 1) ≤ (a ^ 2 / 4 + ((p ^ 2 + q ^ 2 : ℕ) : ℝ)) * δ} with hU
    set D := Set.univ.pi fun _ : Fin p => Set.univ.pi fun _ : Fin q => Metric.closedBall (0 : ℂ) δ with hD
    have hUm : MeasurableSet U := (isClosed_le continuous_matrixEntryNormSum_unitaryPQ_sub_one continuous_const).measurableSet
    have hDm : MeasurableSet D := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ =>
      measurableSet_closedBall
    have hsub : ∀ k ∈ U, ∀ B ∈ D, k * eP B ∈ E := by
      intro k hk B hB
      have hu : l1 (UpqT.mat k - 1) ≤ _ := hk
      have hy := matrixEntryNormSum_upperRightBlockElement_le (B := B) (δ := δ) fun i j => by simpa using hB i trivial j trivial
      have hy2 : 2 * ((p * q : ℕ) : ℝ) * δ ≤ a ^ 2 * δ := by gcongr; linarith
      have hv := hexp (pY B) (by nlinarith [hr.1])
      have e : UpqT.mat (k * eP B) - 1 = (UpqT.mat k - 1) + (NormedSpace.exp (pY B) - 1) +
          (UpqT.mat k - 1) * (NormedSpace.exp (pY B) - 1) := by
        rw [mat_mul, mat_eP]; noncomm_ring
      have b1 := l1_add_le ((UpqT.mat k - 1) + (NormedSpace.exp (pY B) - 1))
        ((UpqT.mat k - 1) * (NormedSpace.exp (pY B) - 1))
      have b2 := l1_add_le (UpqT.mat k - 1) (NormedSpace.exp (pY B) - 1)
      have b3 := matrixEntryAbsSum_mul_le (UpqT.mat k - 1) (NormedSpace.exp (pY B) - 1)
      have b4 : l1 (UpqT.mat k - 1) * l1 (NormedSpace.exp (pY B) - 1) ≤ l1 (UpqT.mat k - 1) * (1 / 20) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hr.2]) (weightAbsEntrySum_nonneg _)
      have b5 : (a ^ 2 / 4 + ((p ^ 2 + q ^ 2 : ℕ) : ℝ)) * δ + 2 * ((p * q : ℕ) : ℝ) * δ = 5 / 4 * (a ^ 2 * δ) := by
        have : ((p ^ 2 + q ^ 2 : ℕ) : ℝ) = a ^ 2 - 2 * ((p * q : ℕ) : ℝ) := by linarith
        rw [this]; ring
      have b6 : l1 (UpqT.mat (k * eP B) - 1) ≤ 7 / 8 * r := by rw [e]; linarith
      obtain ⟨X, hX, hXl⟩ := hlog (k * eP B) (by linarith [hr.1])
      exact ⟨X, show l1 (X : Mat p q) < r by linarith, hX⟩
    have hmE : ENNReal.ofReal (c * ((δ / (9 / 2)) ^ (p ^ 2 + q ^ 2) * (Real.pi * δ ^ 2) ^ (p * q))) ≤ m E := by
      rw [← measure_toMeasurable E, ← lintegral_indicator_one (measurableSet_toMeasurable m E),
        hf _ (measurable_one.indicator (measurableSet_toMeasurable m E)), ENNReal.ofReal_mul hc.le,
        ENNReal.ofReal_mul (by positivity), ← volume_polydisc hδ0, ← lintegral_indicator_const hDm]
      refine mul_le_mul_right (lintegral_mono fun B => ?_) _
      by_cases hB : B ∈ D
      · rw [Set.indicator_of_mem hB]
        refine le_trans ?_ (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (one_le_polJ (Matrix.of B))))
        refine (measure_ball_K p q mK hprob hK0 hleft δ hδ0 (by linarith [hr.2])).trans ?_
        rw [← lintegral_indicator_one hUm]
        refine lintegral_mono fun k => ?_
        by_cases hk : k ∈ U
        · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (subset_toMeasurable m E (hsub k hk B hB))]
          exact le_rfl
        · rw [Set.indicator_of_notMem hk]; exact zero_le
      · rw [Set.indicator_of_notMem hB]; exact zero_le
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div hmE (GlobalTheory.T.lam_ballU_le_ofReal_pow p q lam hlam r hr0))
    rw [← ENNReal.ofReal_div_of_pos (hpos _ (by positivity))]
    congr 1
    have e1 : (18 / 5 * r / a) ^ ((p + q) ^ 2) =
        (18 / 5 * w / a) ^ ((p + q) ^ 2) * (δ ^ (p ^ 2 + q ^ 2) * (δ ^ 2) ^ (p * q)) := by
      rw [← pow_mul, ← pow_add, show p ^ 2 + q ^ 2 + 2 * (p * q) = (p + q) ^ 2 by ring, ← mul_pow, hr']
      congr 1; ring
    have := hpos (18 / 5 * w) (by positivity)
    have := Real.pi_pos
    rw [e1, hQ, div_pow δ, mul_pow Real.pi]
    field_simp
  have h1 : Formalism.L2.Theta.minfDensity (p + q) ≤ 1 :=
    ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
  have h2 := ENNReal.ofReal_le_one.1 (main.trans h1)
  rwa [div_le_one hQ0] at h2
end GlobalTheory.CartanInt
