-- Prove2me | solution 1 for GlobalTheory.Up.BallExPf.exists_unitary_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:03:20.814241+00:00
-- url     : https://prove2.me/submissions/895b780e-0c1b-4e76-8329-ffca23e30317

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_d7.hex_ae.Def_ReciprocityTheory_SemistableReduction_ShareBall
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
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
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_10.hex_87.Thm_ReciprocityTheory_MultiplicativeHeights_sb_J_herm
import Theorems.hex_42.hex_ef.Thm_ReciprocityTheory_MultiplicativeHeights_sb_J_mul_J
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
theorem _root_.solution {r p : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef)
    (hJ : H * signMat p r * H = signMat p r) :
    ∃ g : Matrix (Fin r) (Fin r) ℂ, gᴴ * signMat p r * g = signMat p r ∧ gᴴ * H * g = 1 := by
  set J := signMat p r with hJdef
  have hJJ : J * J = 1 := sb_J_mul_J p r
  have hJh : Jᴴ = J := sb_J_herm p r
  set S := CFC.sqrt H with hS
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hSp : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)
  have hSh : Sᴴ = S := hSp.1
  have hSu : IsUnit S.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have := hH.det_pos
    rw [← hSS, det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  have h1 : (J * S * J).PosSemidef := by
    have := hSp.conjTranspose_mul_mul_same J
    rwa [hJh] at this
  have h2 : (S⁻¹).PosSemidef := hSp.inv
  have hsq1 : (J * S * J) * (J * S * J) = J * H * J := by
    calc (J * S * J) * (J * S * J) = J * S * (J * J) * S * J := by simp only [Matrix.mul_assoc]
      _ = J * H * J := by rw [hJJ, Matrix.mul_one, ← hSS]; simp only [Matrix.mul_assoc]
  have hsq2 : S⁻¹ * S⁻¹ = J * H * J := by
    rw [← Matrix.mul_inv_rev, hSS]
    apply Matrix.inv_eq_right_inv
    calc H * (J * H * J) = (H * J * H) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ, hJJ]
  have he : J * S * J = S⁻¹ := by
    rw [← CFC.sqrt_unique hsq1 h1.nonneg, ← CFC.sqrt_unique hsq2 h2.nonneg]
  have hih : (S⁻¹)ᴴ = S⁻¹ := h2.1
  refine ⟨S⁻¹, ?_, ?_⟩
  · rw [hih]
    conv_lhs => rw [show S⁻¹ * J * S⁻¹ = (J * S * J) * J * S⁻¹ by rw [he]]
    calc J * S * J * J * S⁻¹ = J * S * (J * J) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hJJ, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_right _ _ hSu]
  · rw [hih, ← hSS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hSu]
end GlobalTheory.Up.BallExPf
