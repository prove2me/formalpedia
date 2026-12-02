-- Prove2me | solution 1 for GlobalTheory.PoleExistence.rhX_lower_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:58.287162+00:00
-- url     : https://prove2.me/submissions/a08aeb61-a4d3-4703-beff-98a684b3380e

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_11.hex_ee.Thm_P2M_GlobalTheory_PoleExistence_exists_block_det_ge__6bf9ebcc18d3
import Theorems.hex_a1.hex_bd.Thm_GlobalTheory_FramePotential_norm_dmin_of_isOrth
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_MinorRatioNear_isometry_of_orth
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_b7.hex_d4.Thm_GlobalTheory_Up_lminor_inv_mul_ne_zero
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_Up_rhX_eq_sum
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_89.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cont_dmin
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_dmin_ne_zero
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
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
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
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoleExistence
theorem _root_.solution {r : ℕ} (X : Data E r) {x1 : Frame X.Ψ r} (h1 : IsOrth X x1) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ y in 𝓝 x1, y ∈ X.dom → ∀ x2, IsOrth X x2 → rhX X x2 x1 - t ≤ rhX X x2 y := by
  set i0 : Fin (r + 1) := ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ with hi0
  set k : ℝ := ((Fintype.card X.Ψ : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set u : ℝ := t / (3 * k + 1) with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨δ, hδ, H⟩ := exists_block_det_ge' X.p0_le (c := Real.exp (-u))
    (Real.exp_lt_one_iff.2 (by linarith))
  have ha : ∀ᶠ y in 𝓝 x1, ∀ τ, ‖dmin X.Gm y τ i0‖ < Real.exp u := by
    refine Filter.eventually_all.2 fun τ => ?_
    refine (ExtFPf.cont_dmin X τ i0).norm.continuousAt.eventually (gt_mem_nhds ?_)
    show ‖dmin X.Gm x1 τ i0‖ < _
    rw [FramePotential.norm_dmin_of_isOrth X h1]
    exact Real.one_lt_exp_iff.2 hu0
  have hb : ∀ᶠ y in 𝓝 x1, ∀ τ a b, ‖((mat x1 τ)⁻¹ * mat y τ - 1) a b‖ < δ := by
    refine Filter.eventually_all.2 fun τ => Filter.eventually_all.2 fun a =>
      Filter.eventually_all.2 fun b => ?_
    have hm : Continuous fun x : Frame X.Ψ r => mat x τ := continuous_apply τ
    have hc : Continuous fun y : Frame X.Ψ r => ‖((mat x1 τ)⁻¹ * mat y τ - 1) a b‖ :=
      (((continuous_const.matrix_mul hm).sub continuous_const).matrix_elem a b).norm
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show ‖((mat x1 τ)⁻¹ * mat x1 τ - 1) a b‖ < δ
    rw [Matrix.nonsing_inv_mul _ (ExF.det_ne_of_orth X h1 τ).isUnit, sub_self]
    simpa using hδ
  filter_upwards [ha, hb] with y hya hyb hy x2 h2
  have hx1 := IW.orth_mem_dom X x1 h1
  rw [rhX_eq_sum h2 hx1, rhX_eq_sum h2 hy]
  have s1 : ∑ τ : X.Ψ, Real.log ‖dmin X.Gm x1 τ i0‖ = 0 :=
    Finset.sum_eq_zero fun τ _ => by rw [FramePotential.norm_dmin_of_isOrth X h1, Real.log_one]
  have s2 : ∑ τ : X.Ψ, Real.log ‖dmin X.Gm y τ i0‖ ≤ ∑ _τ : X.Ψ, u :=
    Finset.sum_le_sum fun τ _ => by
      rw [Real.log_le_iff_le_exp (norm_pos_iff.2 (IW.dmin_ne_zero X hy τ _))]
      exact (hya τ).le
  have s3 : ∑ τ : X.Ψ, (Real.log (‖lminor ((mat x2 τ)⁻¹ * mat x1 τ) i0‖ ^ 2) - 2 * u) ≤
      ∑ τ : X.Ψ, Real.log (‖lminor ((mat x2 τ)⁻¹ * mat y τ) i0‖ ^ 2) :=
    Finset.sum_le_sum fun τ _ => by
      have hp := norm_pos_iff.2 (lminor_inv_mul_ne_zero h2 hx1 τ)
      have h3 : ‖lminor ((mat x2 τ)⁻¹ * mat x1 τ) i0‖ * Real.exp (-u) ≤
          ‖lminor ((mat x2 τ)⁻¹ * mat y τ) i0‖ := by
        have := H _ _ (isometry_of_orth X h2 h1 τ) fun a b => (hyb τ a b).le
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _
          (ExF.det_ne_of_orth X h1 τ).isUnit] at this
        exact this
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
  rw [Finset.sum_sub_distrib] at s3
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk] at s2 s3
  have e : t = 3 * k * u + u := by rw [hu]; field_simp
  rw [s1]
  nlinarith
end GlobalTheory.PoleExistence
