-- Prove2me | solution 1 for GlobalTheory.Up.BallExPf.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:49.913134+00:00
-- url     : https://prove2.me/submissions/3375d70a-6042-49f7-852e-43c5f1d1b3dc

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_d7.hex_ae.Def_ReciprocityTheory_SemistableReduction_ShareBall
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_Up_BallExPf_exists_unitary_diag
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
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
theorem _root_.solution {r p : ℕ} {H A P : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef)
    (hA : H * A⁻¹ * H = A) (hP : P.det ≠ 0) (hPA : Pᴴ * A * P = signMat p r) :
    ∃ x : Matrix (Fin r) (Fin r) ℂ, xᴴ * A * x = signMat p r ∧ xᴴ * H * x = 1 := by
  have hJJ := sb_J_mul_J p r
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have hH' : (Pᴴ * H * P).PosDef := hH.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hPu))
  have hAi : A⁻¹ = P * signMat p r * Pᴴ := by
    apply Matrix.inv_eq_left_inv
    have : signMat p r * (Pᴴ * A * P) = 1 := by rw [hPA, hJJ]
    calc P * signMat p r * Pᴴ * A = P * (signMat p r * (Pᴴ * A * P)) * P⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu, Matrix.mul_one]
      _ = 1 := by rw [this, Matrix.mul_one, Matrix.mul_nonsing_inv _ hPu]
  obtain ⟨g, hg1, hg2⟩ := exists_unitary_diag (p := p) hH' (by
    calc Pᴴ * H * P * signMat p r * (Pᴴ * H * P) = Pᴴ * (H * (P * signMat p r * Pᴴ) * H) * P := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hAi, hA, hPA])
  refine ⟨P * g, ?_, ?_⟩
  · rw [← hg1, ← hPA, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · rw [← hg2, conjTranspose_mul]; simp only [Matrix.mul_assoc]
end GlobalTheory.Up.BallExPf
