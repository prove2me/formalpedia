-- Prove2me | solution 1 for GlobalTheory.Up.OrbitInterpolation.exp_neg_phla_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:25:01.765076+00:00
-- url     : https://prove2.me/submissions/86bdeabc-3ea7-4771-be59-21b113a7340a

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
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_Up_OrbitInterpolation_sum_fin_blocks
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_FramePotential_factor_mem
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_FramePotential_lminor_cpt
import Theorems.hex_a1.hex_bd.Thm_GlobalTheory_FramePotential_norm_dmin_of_isOrth
import Theorems.hex_64.hex_43.Thm_GlobalTheory_Up_blockConst_iff
import Theorems.hex_a0.hex_5c.Thm_GlobalTheory_Up_neg_log_factor_le_rhX
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_dmin_ne_zero
import Theorems.hex_74.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_orthogonalFrame_det_ne_zero
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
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
theorem _root_.solution {r : ℕ} {X : Data E r} {x0 : Frame X.Ψ r} (h0 : IsOrth X x0) {la : Wt X.Ψ r}
    (hla : BlockConst X la) (t : ℝ) :
    ∃ K : ℝ, ∀ z ∈ OmF X x0, rhF X x0 z ≤ t → Real.exp (-phla X la (cpt X x0 z)) ≤ K := by
  obtain ⟨a, a', rfl⟩ := blockConst_iff.1 hla
  refine ⟨Real.exp (∑ τ, |(a' τ : ℝ) - a τ| * t), fun z hz ht => Real.exp_le_exp.2 ?_⟩
  have hz' : cpt X x0 z ∈ X.dom := hz
  have hd : ∀ τ i, 0 < ‖dmin X.Gm (cpt X x0 z) τ i‖ := fun τ i =>
    norm_pos_iff.2 (IW.dmin_ne_zero X hz' τ i)
  have hq : ∀ τ (i : Fin r),
      0 < ‖dmin X.Gm (cpt X x0 z) τ i.succ / dmin X.Gm (cpt X x0 z) τ i.castSucc‖ := fun τ i => by
    rw [norm_div]; exact div_pos (hd _ _) (hd _ _)
  unfold phla Data.nfac
  rw [Real.log_prod (fun τ _ => (Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hq τ k) _).ne'),
    neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Real.log_prod (fun k _ => (Real.rpow_pos_of_pos (hq τ k) _).ne'), Finset.mul_sum]
  have e : ∀ i : Fin r, 2 * Real.log (‖dmin X.Gm (cpt X x0 z) τ i.succ /
      dmin X.Gm (cpt X x0 z) τ i.castSucc‖ ^
        (-((if (i : ℕ) < X.p0 then a τ else a' τ : ℤ) : ℝ) / 2)) =
      (if (i : ℕ) < X.p0 then -(a τ : ℝ) else -(a' τ : ℝ)) *
        (Real.log ‖dmin X.Gm (cpt X x0 z) τ i.succ‖ - Real.log ‖dmin X.Gm (cpt X x0 z) τ i.castSucc‖) := by
    intro i
    rw [Real.log_rpow (hq τ i), norm_div, Real.log_div (hd _ _).ne' (hd _ _).ne']
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => e i,
    sum_fin_blocks X.p0_le (fun k => Real.log ‖dmin X.Gm (cpt X x0 z) τ k‖)]
  have z0 : dmin X.Gm (cpt X x0 z) τ 0 = 1 := by simp [dmin, lminor]
  have hl : ∀ M : Matrix (Fin r) (Fin r) ℂ, lminor M (Fin.last r) = M.det := fun M => rfl
  have z1 : ‖dmin X.Gm (cpt X x0 z) τ (Fin.last r)‖ = 1 := by
    have n0 := FramePotential.norm_dmin_of_isOrth X h0 τ (Fin.last r)
    have n1 := FramePotential.lminor_cpt X h0 z τ (Fin.last r)
    have hu : IsUnit (mat x0 τ).det := isUnit_iff_ne_zero.mpr (LUPf.orthogonalFrame_det_ne_zero X x0 h0 τ)
    unfold dmin at n0 ⊢
    rw [hl] at n0 n1 ⊢
    rw [← Matrix.mul_nonsing_inv_cancel_left _ (mat (cpt X x0 z) τ) hu, FrameDegreeData.gram_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, norm_mul, norm_mul, n0,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.norm_conj, n1]
    simp
  have h1 := neg_log_factor_le_rhX h0 hz' τ
  have h2 := (FramePotential.factor_mem X h0 hz' τ).2
  rw [FramePotential.lminor_cpt X h0, norm_one, one_pow, div_one] at h1 h2
  rw [rhX_cpt h0 hz] at h1
  have h3 := Real.log_nonpos (norm_nonneg _) h2
  rw [z0, z1, norm_one, Real.log_one]
  generalize Real.log ‖dmin X.Gm (cpt X x0 z) τ ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩‖ = l at h1 h3 ⊢
  have h4 : -l ≤ t := h1.trans ht
  calc _ = -((a' τ : ℝ) - a τ) * (-l) := by ring
    _ ≤ |(a' τ : ℝ) - a τ| * (-l) := mul_le_mul_of_nonneg_right (neg_le_abs _) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
end GlobalTheory.Up.OrbitInterpolation
