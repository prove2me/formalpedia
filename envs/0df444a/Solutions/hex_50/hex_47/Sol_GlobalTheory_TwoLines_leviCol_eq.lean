-- Prove2me | solution 1 for GlobalTheory.TwoLines.leviCol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T15:00:20.751922+00:00
-- url     : https://prove2.me/submissions/a0b09f69-655f-41f1-98e6-84d0efbe4e9c

import Mathlib
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogNormSq
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_RightMulBorelFirstColumn
import Definitions.hex_99.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumBoundedBelow
import Theorems.hex_a5.hex_6e.Thm_GlobalTheory_TwoLines_wd_affine
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_TwoLines_colSq_pos
import Theorems.hex_db.hex_50.Thm_GlobalTheory_TwoLines_compact_frame_first_column
import Theorems.hex_15.hex_02.Thm_GlobalTheory_TwoLines_det_cpt
import Theorems.hex_3b.hex_d0.Thm_GlobalTheory_TwoLines_det_mat
import Theorems.hex_d4.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_det_cpt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_2f.hex_d9.Thm_ReciprocityTheory_L2DbarEstimates_H_leviLogNormSq
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fa.hex_24.Thm_ReciprocityTheory_L2DbarEstimates_leviLogNormSq
import Theorems.hex_47.hex_35.Thm_ReciprocityTheory_L2DbarEstimates_projPerp_mulVec
import Theorems.hex_36.hex_2e.Thm_ReciprocityTheory_L2DbarEstimates_sqNorm_pos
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



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TwoLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TwoLines
theorem _root_.solution (X : Data E 2) {x0 : Frame X.Ψ 2} {τ : X.Ψ} (h : (mat x0 τ).det ≠ 0)
    (z : V (nd X)) (ξ : Fin (nd X) → ℂ) :
    0 ≤ leviCol X x0 τ z ξ ∧ (ξ (idx X τ) ≠ 0 → 0 < leviCol X x0 τ z ξ) := by
  let g : Fin 2 → V (nd X) → ℂ := fun a w => x0 τ a 0 + x0 τ a 1 * w (idx X τ)
  have hs : ∀ w, colSq (cpt X x0 w) τ = sqNorm fun a => g a w := fun w => by
    simp [colSq, sqNorm, compact_frame_first_column, g, Complex.normSq_eq_norm_sq]
  have hpos : 0 < sqNorm fun a => g a z := hs z ▸ colSq_pos (by rwa [det_cpt])
  have hne : (fun a => g a z) ≠ 0 := fun h0 => by rw [h0] at hpos; simp [sqNorm] at hpos
  have hcd : ∀ a, ContDiffAt ℂ 2 (g a) z := fun a =>
    (contDiff_const.add (contDiff_const.mul
      (EuclideanSpace.proj (idx X τ) : V (nd X) →L[ℂ] ℂ).contDiff)).contDiffAt
  have hL := leviLogNormSq (nd X) 2 g z ξ hcd hne
  have hJ : wJac (nd X) 2 g z *ᵥ ξ = fun a => x0 τ a 1 * ξ (idx X τ) := by
    funext a
    simp [wJac, Matrix.mulVec, dotProduct, g, wd_affine]
  unfold leviCol
  simp only [hs]
  rw [hL, Complex.ofReal_re, hJ]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hpos.le, fun hξ =>
    div_pos (sqNorm_pos fun h0 => ?_) hpos⟩
  rw [projPerp_mulVec] at h0
  set c := ((sqNorm fun a => g a z : ℝ) : ℂ)⁻¹ * (star (fun a => g a z) ⬝ᵥ fun a => x0 τ a 1 * ξ (idx X τ))
  have e0 : x0 τ 0 1 * ξ (idx X τ) - c * (x0 τ 0 0 + x0 τ 0 1 * z (idx X τ)) = 0 := congrFun h0 0
  have e1 : x0 τ 1 1 * ξ (idx X τ) - c * (x0 τ 1 0 + x0 τ 1 1 * z (idx X τ)) = 0 := congrFun h0 1
  rw [det_mat] at h
  have hc : c = 0 := by
    apply (mul_eq_zero_iff_right h).1
    linear_combination x0 τ 0 1 * e1 - x0 τ 1 1 * e0
  apply mul_ne_zero h hξ
  rw [hc] at e0 e1
  linear_combination x0 τ 0 0 * e1 - x0 τ 1 0 * e0
end GlobalTheory.TwoLines
