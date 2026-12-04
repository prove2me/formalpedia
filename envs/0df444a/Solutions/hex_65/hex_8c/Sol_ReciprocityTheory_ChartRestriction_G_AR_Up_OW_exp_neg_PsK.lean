-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.exp_neg_PsK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:22.686896+00:00
-- url     : https://prove2.me/submissions/cd388085-bf48-454f-9481-a9f51ad33c09

import Definitions.hex_a7.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfB
import Definitions.hex_a0.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigCellPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_34.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfC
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
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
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


section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
private lemma nfac_pos_of_mem_dom {x : Frame X.Ψ r} (hx : x ∈ X.dom) (la : Wt X.Ψ r) : 0 < X.nfac la x := by
  have hd : ∀ τ j, dmin X.Gm x τ j ≠ 0 := by
    intro τ j h
    have h' := (hx τ).2 j
    rw [h] at h'
    simp at h'
  unfold Data.nfac
  exact Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (hd τ _) (hd τ _))) _
private lemma nfac_add_nsmul {x : Frame X.Ψ r} (hx : x ∈ X.dom) (la L : Wt X.Ψ r) (T : ℕ) :
    X.nfac (la + T • L) x = X.nfac la x * X.nfac L x ^ T := by
  unfold Data.nfac
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd : ∀ j, dmin X.Gm x τ j ≠ 0 := by
    intro j h
    have h' := (hx τ).2 j
    rw [h] at h'
    simp at h'
  have hpos : 0 < ‖dmin X.Gm x τ i.succ / dmin X.Gm x τ i.castSucc‖ :=
    norm_pos_iff.mpr (div_ne_zero (hd _) (hd _))
  have he : -(((la + T • L) τ i : ℤ) : ℝ) / 2 =
      -((la τ i : ℤ) : ℝ) / 2 + -((L τ i : ℤ) : ℝ) / 2 * (T : ℝ) := by
    have h1 : ((la + T • L) τ i : ℤ) = la τ i + T • L τ i := rfl
    rw [h1, nsmul_eq_mul]
    push_cast
    ring
  rw [he, Real.rpow_add hpos, Real.rpow_mul hpos.le, Real.rpow_natCast]
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Metric
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Metric
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution (Xa : ArchInM X) (Fl : FlatM X Xa) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hs : 0 < ∑ k, Complex.normSq (Fl.s k x)) :
    Real.exp (-PsK Xa Fl x) = Real.exp (-phla X Xa.Fp x) * (∑ k, Complex.normSq (Xa.w k x)) ^ (-(1 / 2 : ℝ)) *
      (∑ k, Complex.normSq (Fl.s k x)) ^ (-((Xa.T : ℝ) - 1 / 2)) := by
  have hn : 0 < X.nfac Xa.L x := nfac_pos_of_mem_dom hx Xa.L
  have hnF : 0 < X.nfac Xa.Fp x := nfac_pos_of_mem_dom hx Xa.Fp
  have hp : ∀ P : Frame X.Ψ r → ℂ,
      X.pnorm Xa.L P x ^ 2 = X.nfac Xa.L x ^ 2 * Complex.normSq (P x) := by
    intro P
    show (‖P x‖ * X.nfac Xa.L x) ^ 2 = _
    rw [Complex.normSq_eq_norm_sq]; ring
  have hW : 0 < ∑ k, Complex.normSq (Xa.w k x) := by
    obtain ⟨k, hk⟩ := Xa.w_nz x hx
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
      (Finset.single_le_sum (f := fun j => Complex.normSq (Xa.w j x))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ k))
  have sw : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 = X.nfac Xa.L x ^ 2 * ∑ k, Complex.normSq (Xa.w k x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hp _
  have ss : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 = X.nfac Xa.L x ^ 2 * ∑ k, Complex.normSq (Fl.s k x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hp _
  have hnf : X.nfac (Xa.Fp + Xa.T • Xa.L) x = X.nfac Xa.Fp x * X.nfac Xa.L x ^ Xa.T :=
    nfac_add_nsmul hx _ _ _
  unfold PsK phla
  rw [sw, ss, hnf, mul_div_mul_left _ _ (pow_pos hn 2).ne', Real.rpow_def_of_pos hW,
    Real.rpow_def_of_pos hs, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_mul (pow_pos hn 2).ne' hW.ne', Real.log_div hs.ne' hW.ne',
    Real.log_mul hnF.ne' (pow_pos hn _).ne']
  simp only [Real.log_pow]
  push_cast
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
