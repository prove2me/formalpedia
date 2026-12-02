-- Prove2me | solution 1 for GlobalTheory.Up.OrbitInterpolation.exists_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:16.064659+00:00
-- url     : https://prove2.me/submissions/eda6c66c-ebc1-4b2a-b51f-f3a45adba5c2

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DminCptEq
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_a5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLeNormDev
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KaFrameOfDelta
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Theorems.hex_f4.hex_84.Thm_GlobalTheory_KronMetric_exp_neg_phla
import Theorems.hex_75.hex_95.Thm_GlobalTheory_MinorRatioNear_dmin_cpt_eq
import Theorems.hex_92.hex_63.Thm_GlobalTheory_OrthNear_dmin_cpt_eq
import Theorems.hex_12.hex_08.Thm_GlobalTheory_OrthNear_isOrth_x0F
import Theorems.hex_50.hex_a1.Thm_GlobalTheory_OrthNear_orthNear
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt
import Theorems.hex_0d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_contDiffAt
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_bf.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_rhF_contDiffAt
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.OrbitInterpolation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.Up.OrbitInterpolation
theorem _root_.solution {r : ℕ} (X : Data E r) (la : Wt X.Ψ r) {ε : ℝ} (hε : 0 < ε) {κ : Frame X.Ψ r → ℝ}
    (hκ : ∀ x ∈ X.dom, 0 < κ x)
    (hloc : ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → κ (cpt X x z) ≤ C * κ x) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 < A ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → z ∈ OmF X x ∧
      rhF X x z ≤ ε ∧ 1 ≤ A * κ x * (Real.exp (-phla X la (cpt X x z)) / κ (cpt X x z)) := by
  obtain ⟨ρ₂, Cκ, hρ₂, hκn⟩ := hloc
  obtain ⟨ρ₁, c, C₁, hρ₁, hc, hON⟩ := OrthNear.orthNear r X la
  have h0 := OrthNear.isOrth_x0F X
  have hz0 := IW.zero_mem_OmF X _ h0
  have hcont : ContinuousAt (rhF X (x0F X)) 0 := (OntoB.rhF_contDiffAt hz0).continuousAt
  have hr0 : rhF X (x0F X) 0 < ε := by rwa [← rhX_cpt h0 hz0, IW.cpt_zero, rhX_self h0]
  obtain ⟨ρ₃, hρ₃, hb⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hr0))
  refine ⟨min ρ₁ (min ρ₂ ρ₃), (|Cκ| + 1) / c ^ 2, lt_min hρ₁ (lt_min hρ₂ hρ₃), by positivity,
    fun x hx z hz => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hz
  obtain ⟨hd, -, -, hn, -⟩ := hON x hx z hz.1
  refine ⟨hd, ?_, ?_⟩
  · have := hb (y := z) (by rw [dist_zero_right]; exact hz.2.2)
    unfold rhF at this ⊢
    simp only [OrthNear.dmin_cpt_eq X hx h0]
    exact this.le
  · have hkx := hκ x (IW.orth_mem_dom X x hx)
    have hkz := hκ _ hd
    have h1 : κ (cpt X x z) ≤ (|Cκ| + 1) * κ x :=
      (hκn x hx z hz.2.1).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cκ]) hkx.le)
    have h2 : c ^ 2 ≤ X.nfac la (cpt X x z) ^ 2 := by gcongr
    rw [KronMetric.exp_neg_phla X la hd]
    calc (1 : ℝ) ≤ ((|Cκ| + 1) * κ x / κ (cpt X x z)) * (X.nfac la (cpt X x z) ^ 2 / c ^ 2) :=
          one_le_mul_of_one_le_of_one_le ((one_le_div hkz).2 h1) ((one_le_div (by positivity)).2 h2)
      _ = _ := by ring
end GlobalTheory.Up.OrbitInterpolation
