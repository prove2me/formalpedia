-- Prove2me | solution 1 for GlobalTheory.ThetaRecordCompare.premises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:40:03.609384+00:00
-- url     : https://prove2.me/submissions/f012370c-ed39-4e08-92f8-dc9288b178e5

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaWeightedNorm
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound
import Definitions.hex_cb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameThetaConstPos
import Theorems.hex_74.hex_5b.Thm_GlobalTheory_ThetaRecordCompare_gaps_add
import Theorems.hex_f9.hex_52.Thm_GlobalTheory_ThetaRecordCompare_pair_add
import Theorems.hex_db.hex_67.Thm_GlobalTheory_FrameThetaCompare_T_pos
import Theorems.hex_1f.hex_96.Thm_GlobalTheory_FrameThetaCompare_base_psi_levi_lower_bound
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_FrameThetaCompare_bdd_of_upper
import Theorems.hex_24.hex_eb.Thm_GlobalTheory_FrameThetaCompare_card_pos
import Theorems.hex_42.hex_93.Thm_GlobalTheory_FrameThetaCompare_chart_smooth
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_FrameThetaCompare_curvDe_eq_omRh
import Theorems.hex_ab.hex_b9.Thm_GlobalTheory_FrameThetaCompare_curvDe_nonneg
import Theorems.hex_f4.hex_88.Thm_GlobalTheory_FrameThetaCompare_curv_lin
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_FrameThetaCompare_frame_theta_const_pos
import Theorems.hex_0e.hex_d0.Thm_GlobalTheory_FrameThetaCompare_frame_theta_weight_pos
import Theorems.hex_41.hex_50.Thm_GlobalTheory_FrameThetaCompare_lower_iff
import Theorems.hex_40.hex_17.Thm_GlobalTheory_FrameThetaCompare_mem_SS_iff
import Theorems.hex_15.hex_cf.Thm_GlobalTheory_FrameThetaCompare_posL
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_FrameThetaCompare_smooth_of_chart
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FrameThetaCompare_transfer
import Theorems.hex_3c.hex_a4.Thm_GlobalTheory_FrameThetaCompare_upper_iff
import Theorems.hex_0a.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_upper_iff
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightedNorm
open GlobalTheory.FrameThetaCompare (transfer curv_lin diagForm chart_smooth smooth_of_chart mem_SS_iff lower_iff
  upper_iff bdd_of_upper curvDe_eq_omRh curvDe_nonneg card_pos)
open GlobalTheory GlobalTheory.ThetaRecordCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r}
namespace GlobalTheory.ThetaRecordCompare
theorem _root_.solution (A : ArchInM X) (h : Side A) :
    (∃ b m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < b ∧ b < m ∧
      ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        m * leviRh X x0 z ξ ≤ leviO X x0 (phla X A.Fp) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X A.L) z ξ) ∧
    (∃ b m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < b ∧ b < m ∧
      ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        m * leviRh X x0 z ξ ≤ leviO X x0 (phla X A.Fp) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X A.L) z ξ + (1 + A.c1 / A.a1) * leviO X x0 A.ps0 z ξ) ∧
    (∃ b m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < b ∧
      b ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) + b < m ∧
      ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        m * leviRh X x0 z ξ ≤ leviO X x0 (phla X A.Fp) z ξ - leviDens X x0 z ξ) ∧
    (∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ leviO X x0 (phla X A.L) z ξ) ∧
    (∃ C : ℝ, ∀ x ∈ X.dom, A.ps0 x ≤ C) ∧
    (∀ P, X.IsBddSec A.Fp P → P ∈ X.SS A.Fp) ∧
    ∀ (k : ℕ) P, X.IsBddSec (A.Fp + k • A.L) P → P ∈ X.SS (A.Fp + k • A.L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨η, h7, h8⟩, h9⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := arch_gaps A h1 h2
  have hT := T_pos A.n_ge A.T_ge
  have hb : 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb X := by
    have a : (0 : ℝ) < X.Ψ.card := by exact_mod_cast card_pos A.n_ge
    have b : (0 : ℝ) < r := by exact_mod_cast h1.trans h2
    have : 0 < (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 := by positivity
    unfold bb
    linarith
  have hL : ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      0 ≤ leviO X x0 (phla X A.L) z ξ := fun x0 ho z hz ξ => by
    by_cases hξ : ξ = 0
    · subst hξ; simp [leviO, leviM, leviV]
    · exact (A.posL x0 (IW.orth_mem_dom X x0 ho) z hz ξ hξ).le
  have hA : ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
      19 / 5 * (A.T : ℝ) * leviRh X x0 z ξ ≤ leviO X x0 (phla X A.Fp) z ξ - leviDens X x0 z ξ -
        (nd X : ℝ) * leviO X x0 (phla X A.L) z ξ := fun x0 ho z hz ξ => by
    have := h8 x0 ho z hz ξ
    have := mul_nonneg h7.le (hL x0 ho z hz ξ)
    linarith
  refine ⟨⟨bb X, _, hb, by linarith, hA⟩, ⟨bb X, _, hb, h5, fun x0 ho z hz ξ => ?_⟩,
    ⟨bb X, _, hb, h6, h9⟩, hL, (arch_extra A).2.2.2.1,
    fun P => cusp_of_gaps A.n_ge h1 h2 g3 g4,
    fun k P => cusp_of_gaps A.n_ge h1 h2 (gaps_add g3 (gapsGe_mono g1 zero_le_one) k) (pair_add g4 g2 k)⟩
  have a := hA x0 ho z hz ξ
  have b := A.base_psi_levi_lower_bound x0 (IW.orth_mem_dom X x0 ho) z hz ξ
  have c : leviM X (phla X A.de) x0 z ξ = 2 * leviRh X x0 z ξ := levi_twoDelta h3 ho hz ξ
  have ht : 0 ≤ 1 + A.c1 / A.a1 := by have := A.frame_theta_const_pos; have := A.frame_theta_weight_pos; positivity
  have d := mul_le_mul_of_nonneg_left b ht
  have e := mul_le_mul_of_nonneg_right A.rr_le (leviRh_nonneg X ho hz ξ)
  rw [c] at d
  unfold leviO at *
  nlinarith
end GlobalTheory.ThetaRecordCompare
