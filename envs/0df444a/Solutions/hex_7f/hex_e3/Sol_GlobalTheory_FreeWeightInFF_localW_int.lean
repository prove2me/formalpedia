-- Prove2me | solution 1 for GlobalTheory.FreeWeightInFF.localW_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:52:32.633787+00:00
-- url     : https://prove2.me/submissions/b7b78cbb-a6f3-45dd-8186-541374d772df

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_ce.hex_0c.Thm_GlobalTheory_FreeWeightInFF_phiW_le_local
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_5f.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_nfac_cont
import Theorems.hex_ea.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_cont
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)
namespace GlobalTheory.FreeWeightInFF
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (h : Frame X.Ψ r → ℂ) {y : Frame X.Ψ r} (hy : y ∈ X.dom)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∫⁻ z in Metric.ball (0 : V (nd X)) ρ, ENNReal.ofReal (‖h (cpt X y z)‖ ^ 2 *
      (∑ k, ‖Fl.s k (cpt X y z)‖ ^ 2) ^ (-((n : ℝ) - 1 / 2))) < ⊤) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ∫⁻ z in Metric.ball (0 : V (nd X)) ρ', phiW Xa Fl G n h (cpt X y z) < ⊤ := by
  have hO : IsOpen (OmF X y) := ReciprocityTheory.ChartRestriction.G.AR.Up.ExF.isOpen_OmF X y
  have h0 : (0 : V (nd X)) ∈ OmF X y := by
    show cpt X y 0 ∈ X.dom
    rw [ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero X y]
    exact hy
  have hwc : ContinuousOn (fun z => ∑ k, ‖Xa.w k (cpt X y z)‖ ^ 2) (OmF X y) :=
    continuousOn_finsetSum _ fun k _ =>
      ((((Xa.w_van k).1.1.1.1.continuousOn).comp
        (ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.cpt_cont X y).continuousOn fun z hz => hz).norm).pow 2
  have hpos0 : 0 < ∑ k, ‖Xa.w k (cpt X y 0)‖ ^ 2 := GlobalTheory.Up.sum_normSq_w_pos Xa (x := cpt X y 0) h0
  have hFc : ContinuousAt (fun z => X.nfac G (cpt X y z) ^ 2 *
      (∑ k, ‖Xa.w k (cpt X y z)‖ ^ 2) ^ (-(1 / 2 : ℝ))) 0 :=
    (((ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.nfac_cont (X := X) (x0 := y) G).continuousAt
      (hO.mem_nhds h0)).pow 2).mul ((hwc.continuousAt (hO.mem_nhds h0)).rpow_const (Or.inl hpos0.ne'))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hFc.eventually (gt_mem_nhds (lt_add_one _))).and (hO.mem_nhds h0))
  refine ⟨min ρ ε, lt_min hρ hε, ?_⟩
  calc ∫⁻ z in Metric.ball (0 : V (nd X)) (min ρ ε), phiW Xa Fl G n h (cpt X y z)
      ≤ ∫⁻ z in Metric.ball (0 : V (nd X)) (min ρ ε),
          ENNReal.ofReal (X.nfac G (cpt X y 0) ^ 2 * (∑ k, ‖Xa.w k (cpt X y 0)‖ ^ 2) ^ (-(1 / 2 : ℝ)) + 1) *
          ENNReal.ofReal (‖h (cpt X y z)‖ ^ 2 * (∑ k, ‖Fl.s k (cpt X y z)‖ ^ 2) ^ (-((n : ℝ) - 1 / 2))) := by
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ?_
        have hz' := hball z (Metric.ball_subset_ball (min_le_right ρ ε) hz)
        exact (phiW_le_local Xa Fl G hn h (x := cpt X y z) hz'.2).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hz'.1.le) le_rfl)
    _ = ENNReal.ofReal (X.nfac G (cpt X y 0) ^ 2 * (∑ k, ‖Xa.w k (cpt X y 0)‖ ^ 2) ^ (-(1 / 2 : ℝ)) + 1) *
          ∫⁻ z in Metric.ball (0 : V (nd X)) (min ρ ε),
            ENNReal.ofReal (‖h (cpt X y z)‖ ^ 2 * (∑ k, ‖Fl.s k (cpt X y z)‖ ^ 2) ^ (-((n : ℝ) - 1 / 2))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((lintegral_mono_set (Metric.ball_subset_ball (min_le_left ρ ε))).trans_lt hint)
end GlobalTheory.FreeWeightInFF
