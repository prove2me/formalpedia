-- Prove2me | solution 2 for GlobalTheory.RowsFinMult.rows_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:18:44.832712+00:00
-- url     : https://prove2.me/submissions/64dfef7f-28af-4833-8e78-ba9e0938293e

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_bc.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocDecOfDecGap
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousRepresentativeProperties
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdempotentIntertwinerImagesCuspidalOfLevelStatement
import Definitions.hex_6d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureFundamentalDomainLtOfDeepPointBoundStatement
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamilyStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRepresentativeBoundedEvaluation
import Definitions.hex_31.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfLe
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRowRepresentativesLowestKTypeStatement
import Definitions.hex_37.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneCountingHypotheses
import Definitions.hex_d5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqFundamentalDomainInter
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
import Theorems.hex_9e.hex_53.Thm_GlobalTheory_RowsFinMult_finiteDimensional_of_bound
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_RowsFinMult_vol_lt_top
import Theorems.hex_70.hex_45.Thm_GlobalTheory_RowsFinMult_half_le_least
import Theorems.hex_f2.hex_6c.Thm_GlobalTheory_RowsFinMult_bessel
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_RowsFinMult_card_le_of_pointwise
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_e6.Thm_GlobalTheory_Dec_countHyp_isKTypeOf_lowKSub
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_Dec_countHyp_numerics
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Dec_locDec_of_decGap
import Theorems.hex_60.hex_a3.Thm_GlobalTheory_EvalBound_exists_contRep_bound_of_isKTypeOf
import Theorems.hex_f3.hex_04.Thm_GlobalTheory_GaugeConst_exists_unique_isGauge
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_uMat_expU
import Theorems.hex_42.hex_35.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainstLinear_apply
import Theorems.hex_47.hex_11.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainst_apply
import Theorems.hex_d8.hex_38.Thm_GlobalTheory_IntertwinerFrame_exists_orthonormal_frame_of_le
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_T_deepPoint_bound_cuspidalIsometricIntertwinerFamily
import Theorems.hex_b3.hex_b7.Thm_GlobalTheory_T_exists_continuousRowRepresentatives_lowestKType
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_T_idempotent_intertwiner_images_cuspidal_of_level
import Theorems.hex_bb.hex_3c.Thm_GlobalTheory_T_measure_fundamentalDomain_lt_of_deepPoint_bound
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.uMat_expU
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainstLinear_apply
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainst_apply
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


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.RowsFinMult
private theorem le_mul_div_of_le_mul_div_of_mul_le (S P Q R Dr V e : ℝ) (hV : 0 < V) (hDr : 0 ≤ Dr)
    (h1 : S ≤ P * Dr * Q / R) (h2 : P * Q / R * V ≤ e) : S ≤ Dr * e / V := by
  have h3 : P * Q / R ≤ e / V := by
    rw [le_div_iff₀ hV]
    exact h2
  calc S ≤ P * Dr * Q / R := h1
    _ = (P * Q / R) * Dr := by ring
    _ ≤ (e / V) * Dr := mul_le_mul_of_nonneg_right h3 hDr
    _ = Dr * e / V := by ring
end GlobalTheory.RowsFinMult
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RowsFinMult
namespace GlobalTheory.RowsFinMult
theorem _root_.solution : GlobalTheory.DSId.DecGap → GlobalTheory.FlagMeas.AbsoluteVolume → ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) := by
  intro hD hV B Cg n₀ d p q b hn₀ hH
  have hB : IsDSData B d := hH.1
  have hs : SigIs B p q := hH.2.1
  have hqn : q ^ 2 ≤ B.I.n := hH.2.2.2.1
  have hn8 : 8 ≤ B.I.n := le_trans hn₀ hH.2.2.1
  have hg : 1 ≤ B.g := hH.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hrd, hf1, -, -, -, hrk, -, -, -, hts, -, h, -, hgap, hbig40, -, -, h120, -⟩ :=
    GlobalTheory.Dec.countHyp_numerics B Cg n₀ d p q b hn₀ hH
  have hK := GlobalTheory.Dec.countHyp_isKTypeOf_lowKSub B Cg n₀ d p q b hn₀ hH
  have h120' : ∀ v, 120 * (B.I.n : ℝ) * ((rkR (B.I.ε v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by
    intro v
    rw [hrk v]
    exact h120
  have hLoc := GlobalTheory.Dec.locDec_of_decGap hD B d h hB hgap h120'
  have hE := GlobalTheory.T.idempotent_intertwiner_images_cuspidal_of_level B d h hB hK hg h120' hLoc hbig40
  obtain ⟨hvpos, hvtop⟩ := vol_lt_top hV B p q hs hqn hn8 hrd
  obtain ⟨C, hC⟩ := GlobalTheory.EvalBound.exists_contRep_bound_of_isKTypeOf B d hB hK (by omega) hg
  have hw1 : ‖B.tens B.w‖ = 1 := by
    have e' : ∀ v, ⟪B.w v, B.w v⟫_ℂ = 1 := fun v => by
      rw [inner_self_eq_norm_sq_to_K, (hB v).2.2.1.1]
      simp
    have e3 : ‖B.tens B.w‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, B.tens_spec.1, Finset.prod_congr rfl (fun v _ => e' v),
        Finset.prod_const_one]
      simp
    have e4 := norm_nonneg (B.tens B.w)
    nlinarith
  choose c hc0 hc hcu using fun v => GlobalTheory.GaugeConst.exists_unique_isGauge B.I.n (B.I.ε v)
  have hVpos : 0 < (B.I.muA B.μf B.fund).toReal := ENNReal.toReal_pos hvpos.ne' hvtop.ne
  set V := (B.I.muA B.μf B.fund).toReal with hVdef
  set m : ℝ := min (1 / 2) (tauStar B q b) with hmdef
  have hm : 0 < m := lt_min (by norm_num) hts
  set M : ℝ := m⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) with hMdef
  set e : ℝ := Real.exp (-((B.I.n : ℝ) ^ 2 * B.I.f)) with hedef
  have he : e ≤ 1 / 2 := by
    have hy1 : (1 : ℝ) ≤ (B.I.n : ℝ) ^ 2 * B.I.f := by
      have a1 : (8 : ℝ) ≤ B.I.n := by exact_mod_cast hn8
      have a2 : (1 : ℝ) ≤ B.I.f := by exact_mod_cast hf1
      nlinarith
    have a3 := Real.add_one_le_exp ((B.I.n : ℝ) ^ 2 * B.I.f)
    have a4 : e * Real.exp ((B.I.n : ℝ) ^ 2 * B.I.f) = 1 := by
      rw [hedef, ← Real.exp_add]
      simp
    have a5 := Real.exp_pos (-((B.I.n : ℝ) ^ 2 * B.I.f))
    rw [← hedef] at a5
    nlinarith
  refine finiteDimensional_of_bound _ (Nat.ceil (2 * (C ^ 2 * M ^ 2) * V)) (fun S hS hSfd => ?_)
  have hSH : S ≤ B.I.HomS B.σs B.μf B.fund B.R := fun A hA => (hE A (hS hA)).1
  obtain ⟨T, hTS, hiso, horth⟩ :=
    GlobalTheory.IntertwinerFrame.exists_orthonormal_frame_of_le B d hB S hSH hSfd
  have hTH : ∀ i, T i ∈ B.I.HomS B.σs B.μf B.fund B.R := fun i => hSH (hTS i)
  have hTk : ∀ i u, ∀ k ∈ B.I.Kg B.g, B.R (1, k) (T i u) = T i u :=
    fun i u => ((hE _ (hS (hTS i))).2 u).2
  have hTc : ∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u)) :=
    fun i u => ((hE _ (hS (hTS i))).2 u).1
  choose Fr hFr using fun i => GlobalTheory.T.exists_continuousRowRepresentatives_lowestKType B d hB hK hg (T i) (hTH i) (fun u k hk => hTk i u k hk)
  have hmem : B.tens B.w ∈ GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.VP B 0 := by
    apply Submodule.subset_span
    refine ⟨[], B.w, by simp, fun v => (hB v).2.2.1.2, ?_⟩
    first
    | rfl
    | simp [GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.wordAct]
  have hG : ∀ i, IsContRep B (T i (B.tens B.w)) (Fr i (B.tens B.w)) :=
    fun i => (hFr i 0 _ hmem).1
  have hy : ∀ i, ‖T i (B.tens B.w)‖ = 1 := fun i => by rw [hiso, hw1]
  have hD0 : (0 : ℝ) ≤ (Module.finrank ℂ S) := Nat.cast_nonneg _
  have hpt : ∀ x, ∑ i, ‖Fr i (B.tens B.w) x‖ ^ 2 ≤ (Module.finrank ℂ S) * e / V + C ^ 2 * M ^ 2 := by
    intro x
    have hfirst : 0 ≤ ((Module.finrank ℂ S) : ℝ) * e / V := by positivity
    have hsecond : 0 ≤ C ^ 2 * M ^ 2 := by positivity
    by_cases hx : 1 ≤ q ∧ least B.I x < tauStar B q b
    · have h1 := GlobalTheory.T.deepPoint_bound_cuspidalIsometricIntertwinerFamily B Cg n₀ d p q b c x (Module.finrank ℂ S) T Fr hn₀ hx.1 hH hc hx.2 hFr hiso hTc
      have h2 := (GlobalTheory.T.measure_fundamentalDomain_lt_of_deepPoint_bound hV B Cg n₀ d p q b c x hn₀ hx.1 hH hc hx.2).2
      have hvv : ‖GlobalTheory.Deep.vv B Fr (B.tens B.w) x‖ ^ 2 = ∑ i, ‖Fr i (B.tens B.w) x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [GlobalTheory.Deep.vv]
      rw [hvv] at h1
      have h3 := le_mul_div_of_le_mul_div_of_mul_le _ _ _ _ _ _ _ hVpos hD0 h1 h2
      linarith
    · have htau : m ≤ tau1 B.I x := by
        show m ≤ min (1 / 2) (least B.I x)
        rcases Nat.eq_zero_or_pos q with hq0 | hq1
        · have hl := half_le_least B.I (by omega) (fun v => by rw [hrk v, hq0]) x
          rw [min_eq_left hl]
          exact min_le_left _ _
        · have hle : tauStar B q b ≤ least B.I x := by
            by_contra hlt
            exact hx ⟨hq1, not_le.mp hlt⟩
          exact min_le_min le_rfl hle
      have hb := bessel B C (fun x => (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f)) (B.tens B.w) hw1 hC
        T (fun i => Fr i (B.tens B.w)) hTH (fun i => hTk i _) hiso horth hG x
      have ht0 : 0 ≤ (tau1 B.I x)⁻¹ := inv_nonneg.mpr (le_trans hm.le htau)
      have ht1 : (tau1 B.I x)⁻¹ ≤ m⁻¹ := inv_anti₀ hm htau
      have ht2 : (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) ≤ M := pow_le_pow_left₀ ht0 ht1 _
      have ht3 : 0 ≤ (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) := pow_nonneg ht0 _
      have h4 : (C * (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f)) ^ 2 ≤ C ^ 2 * M ^ 2 := by
        rw [mul_pow]
        gcongr
      linarith
  have hK0 : 0 ≤ ((Module.finrank ℂ S) : ℝ) * e / V + C ^ 2 * M ^ 2 := by positivity
  have hcard := card_le_of_pointwise B hvtop (fun i => T i (B.tens B.w)) (fun i => Fr i (B.tens B.w))
    hy hG _ hK0 hpt
  rw [← hVdef, add_mul, div_mul_cancel₀ _ hVpos.ne'] at hcard
  have hDB : ((Module.finrank ℂ S) : ℝ) ≤ 2 * (C ^ 2 * M ^ 2) * V := by nlinarith
  have hfin : ((Module.finrank ℂ S) : ℝ) ≤ (Nat.ceil (2 * (C ^ 2 * M ^ 2) * V) : ℕ) := le_trans hDB (Nat.le_ceil _)
  exact_mod_cast hfin
end GlobalTheory.RowsFinMult
