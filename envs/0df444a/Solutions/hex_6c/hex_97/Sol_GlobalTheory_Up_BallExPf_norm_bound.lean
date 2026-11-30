-- Prove2me | solution 1 for GlobalTheory.Up.BallExPf.norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:57.033582+00:00
-- url     : https://prove2.me/submissions/32b45de8-99c4-47b2-ae7a-0dd1c1caf17d

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_d7.hex_ae.Def_ReciprocityTheory_SemistableReduction_ShareBall
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Theorems.hex_b8.hex_c1.Thm_GlobalTheory_Up_BallExPf_hq_ct_mul
import Theorems.hex_06.hex_83.Thm_GlobalTheory_Up_BallExPf_one_add_le_lminor_sq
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
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_d6.hex_38.Thm_ReciprocityTheory_MultiplicativeHeights_boundedBall_holds
import Theorems.hex_10.hex_87.Thm_ReciprocityTheory_MultiplicativeHeights_sb_J_herm
import Theorems.hex_42.hex_ef.Thm_ReciprocityTheory_MultiplicativeHeights_sb_J_mul_J
import Theorems.hex_69.hex_d3.Thm_ReciprocityTheory_MultiplicativeHeights_sb_negSq_eq
import Theorems.hex_b3.hex_4b.Thm_ReciprocityTheory_MultiplicativeHeights_sb_normSq_mulVec_le
import Theorems.hex_12.hex_42.Thm_ReciprocityTheory_MultiplicativeHeights_sb_normSq_nonneg
import Theorems.hex_1d.hex_ea.Thm_ReciprocityTheory_MultiplicativeHeights_sb_posSq_eq
import Theorems.hex_f2.hex_7f.Thm_ReciprocityTheory_MultiplicativeHeights_sb_re_dot_J
import Theorems.hex_e3.hex_57.Thm_ReciprocityTheory_MultiplicativeHeights_sb_re_star_dot
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.BallExPf
open Matrix ReciprocityTheory.MultiplicativeHeights
open scoped ComplexOrder MatrixOrder
namespace GlobalTheory.Up.BallExPf
theorem _root_.solution {n p : ℕ} (h : p ≤ n) (g : Matrix (Fin n) (Fin n) ℂ)
    (hg : gᴴ * signMat p n * g = signMat p n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl : -Real.log (1 / ‖ReciprocityTheory.ChartRestriction.G.FD.lminor g ⟨p, Nat.lt_succ_of_le h⟩‖ ^ 2) ≤ s ^ 2)
    (u : Fin n → ℂ) :
    normSq (g⁻¹ *ᵥ u) ≤ (1 + s) / (1 - s) * normSq u ∧
      normSq (g *ᵥ u) ≤ (1 + s) / (1 - s) * normSq u := by
  set J := signMat p n with hJdef
  have hJJ : J * J = 1 := sb_J_mul_J p n
  have hJh : Jᴴ = J := sb_J_herm p n
  have hinv : g⁻¹ = J * gᴴ * J := by
    apply Matrix.inv_eq_left_inv
    calc J * gᴴ * J * g = J * (gᴴ * J * g) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, hJJ]
  have hgu : IsUnit g.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have e := congrArg det hg
    have e2 := congrArg det hJJ
    rw [det_mul, h0, mul_zero] at e
    rw [det_mul, ← e, det_one] at e2
    simp at e2
  have hinvH : (g⁻¹)ᴴ = J * g * J := by
    rw [hinv, conjTranspose_mul, conjTranspose_mul, hJh, conjTranspose_conjTranspose, Matrix.mul_assoc]
  set c := ∑ a, ∑ b, ‖(sbDn p n * g * sbDp p n) a b‖ ^ 2 with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1 := one_add_le_lminor_sq h g hg
  rw [← hc] at hc1
  have hcs : c ≤ s ^ 2 * (1 + c) := by
    rw [one_div, Real.log_inv, neg_neg] at hl
    have a1 : Real.log (1 + c) ≤ s ^ 2 := (Real.log_le_log (by linarith) hc1).trans hl
    have a2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + c by linarith)
    have a3 : 1 - (1 + c)⁻¹ = c / (1 + c) := by field_simp; ring
    rw [a3] at a2
    exact (div_le_iff₀ (by linarith)).1 (a2.trans a1)
  have hB := boundedBall_holds n p ((g⁻¹)ᴴ * g⁻¹) s
    (Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hgu))))
    (by
      rw [← hJdef, hinvH]
      calc J * g * J * g⁻¹ * J * (J * g * J * g⁻¹) = J * g * J * g⁻¹ * (J * J) * g * J * g⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = J * g * (J * J) * g⁻¹ := by
            rw [hJJ, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_right _ _ hgu]
            simp only [Matrix.mul_assoc, hJJ]
        _ = J := by rw [hJJ, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_right _ _ hgu])
    hs0 hs1 (by
      intro v hv
      set w := g⁻¹ *ᵥ v with hw
      have hvw : g *ᵥ w = v := by rw [hw, mulVec_mulVec, Matrix.mul_nonsing_inv _ hgu, one_mulVec]
      have hJw : J *ᵥ w = w := by
        rw [← hJdef, ← mulVec_mulVec, ← hw, hinvH, mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hJJ, Matrix.one_mul] at hv
        have := congrArg (fun y => g⁻¹ *ᵥ y) hv
        simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left _ _ hgu, ← hw] using this
      have hDw : sbDp p n *ᵥ w = w := by
        funext k
        have := congrFun hJw k
        simp only [hJdef, signMat, mulVec_diagonal, sgn, sbDp] at this ⊢
        split_ifs at this ⊢
        · simp
        · linear_combination (1 / 2 : ℂ) * this
      have b1 : negSq p v ≤ c * normSq w := by
        rw [sb_negSq_eq, ← hvw]
        conv_lhs => rw [← hDw, mulVec_mulVec, mulVec_mulVec]
        exact sb_normSq_mulVec_le _ _
      have b2 : posSq p v - negSq p v = normSq w := by
        rw [← sb_re_dot_J, ← hJdef, ← sb_re_star_dot]
        conv_rhs => rw [show star w ⬝ᵥ w = star w ⬝ᵥ ((gᴴ * J * g) *ᵥ w) by rw [hg, hJw]]
        rw [← mulVec_mulVec, ← mulVec_mulVec, hvw, dotProduct_mulVec (star w), vecMul_conjTranspose,
          star_star, hvw]
      have b3 : 0 ≤ normSq w := sb_normSq_nonneg w
      have b4 : 0 ≤ posSq p v := by rw [sb_posSq_eq]; exact sb_normSq_nonneg _
      have b5 : negSq p v * (1 + c) ≤ s ^ 2 * posSq p v * (1 + c) := by
        have := mul_le_mul_of_nonneg_right hcs b4
        rw [← b2] at b1
        nlinarith
      exact le_of_mul_le_mul_right b5 (by linarith))
  refine ⟨?_, ?_⟩
  · have := (hB u).1
    rwa [hq_ct_mul] at this
  · have := (hB (g *ᵥ u)).2
    rwa [hq_ct_mul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hgu, one_mulVec] at this
end GlobalTheory.Up.BallExPf
