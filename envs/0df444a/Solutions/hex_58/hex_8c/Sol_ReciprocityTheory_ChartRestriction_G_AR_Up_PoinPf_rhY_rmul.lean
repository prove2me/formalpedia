-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.rhY_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:13:41.170402+00:00
-- url     : https://prove2.me/submissions/adc61add-a55a-4779-b519-f358b7b42ecc

import Definitions.hex_5d.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfE
import Definitions.hex_19.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPf
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Theorems.hex_b6.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lminor_mul_upper
import Theorems.hex_d6.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lminor_gM_rmul
import Theorems.hex_92.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_prod_bdiag_ne
import Theorems.hex_b5.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lminor_gM_ne
import Theorems.hex_0b.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_dmin_ne
import Theorems.hex_9a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_dmin_ne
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (X : Data E r) {x0 y : Frame X.Ψ r} (hx0 : IsOrth X x0) (hy : y ∈ X.dom)
    {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) : rhY X x0 (rmul y b) = rhY X x0 y := by
  have hgram : ∀ (y : Frame X.Ψ r) (σ : X.Ψ), gram σ.1 X.Gm (mat y σ) =
      (mat y σ)ᵀ * X.Gm.map σ.1 * (mat y σ).map (starRingEnd ℂ) := by
    intro y σ
    ext a b
    simp only [gram, hermC, col, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdet : ∀ y : Frame X.Ψ r, IsOrth X y → ∀ σ : X.Ψ, IsUnit (mat y σ).det := by
    intro y hy σ
    have h := congrArg Matrix.det (hy σ)
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_mul, zero_mul] at h
    refine (Finset.prod_ne_zero_iff.2 fun a _ => ?_) h.symm
    simp only [sgn]
    split_ifs <;> norm_num
  have hlt : ∀ (N : Matrix (Fin r) (Fin r) ℂ) (i : Fin (r + 1)), lminor Nᵀ i = lminor N i := by
    intro N i
    unfold lminor
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  have hdm : ∀ σ : X.Ψ, dmin X.Gm (rmul y b) σ (i0 X) = dmin X.Gm y σ (i0 X) *
      (∏ j : Fin (i0 X), mat b σ (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j)
        (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j)) *
      starRingEnd ℂ (∏ j : Fin (i0 X), mat b σ (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j)
        (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j)) := by
    intro σ
    unfold dmin
    have e : gram σ.1 X.Gm (mat (rmul y b) σ) =
        (mat b σ)ᵀ * gram σ.1 X.Gm (mat y σ) * (mat b σ).map (starRingEnd ℂ) := by
      rw [hgram, hgram, show mat (rmul y b) σ = mat y σ * mat b σ from rfl, Matrix.transpose_mul,
        Matrix.map_mul]
      simp only [Matrix.mul_assoc]
    have hTb : ((mat b σ).map (starRingEnd ℂ)).BlockTriangular id := fun a c h => by
      simp [Matrix.map_apply, mat, Matrix.of_apply, (hb σ).2 a c h]
    have hTb' : (mat b σ).BlockTriangular id := fun a c h => (hb σ).2 a c h
    have hL : lminor ((mat b σ)ᵀ * gram σ.1 X.Gm (mat y σ)) (i0 X) =
        lminor (gram σ.1 X.Gm (mat y σ)) (i0 X) *
          ∏ j : Fin (i0 X), mat b σ (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j)
            (Fin.castLE (Nat.le_of_lt_succ (i0 X).isLt) j) := by
      rw [← hlt, Matrix.transpose_mul, Matrix.transpose_transpose, lminor_mul_upper _ _ hTb', hlt]
    rw [e, lminor_mul_upper _ _ hTb, hL, map_prod]
    simp only [Matrix.map_apply]
  unfold rhY
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hdm σ, lminor_gM_rmul X x0 y hb σ (i0 X)]
  have hP := prod_bdiag_ne X hb σ (i0 X)
  have hd := dmin_ne X hy σ (i0 X)
  have hl := lminor_gM_ne X hx0 hy σ
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
    Real.log_mul (by positivity) (norm_ne_zero_iff.2 hP),
    Real.log_mul (norm_ne_zero_iff.2 hd) (norm_ne_zero_iff.2 hP),
    Real.log_mul (norm_ne_zero_iff.2 hl) (norm_ne_zero_iff.2 hP)]
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
