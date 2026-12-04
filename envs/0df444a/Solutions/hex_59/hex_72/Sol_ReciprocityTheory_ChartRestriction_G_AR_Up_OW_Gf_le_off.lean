-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.Gf_le_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:51:28.01631+00:00
-- url     : https://prove2.me/submissions/c0234eb8-97de-49fb-94b6-a532c380eee5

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
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution (Xa : ArchInM X) (Fl : FlatM X Xa) (g : Frame X.Ψ r → ℂ) (K : ℝ) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) (hK : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 ≤ K * ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) :
    Gf Xa Fl g x ≤ ENNReal.ofReal (1 / (max K 0 + 1)) ^ (-((Xa.T : ℝ) - 1 / 2)) *
      ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) g x ^ 2 *
        (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ (-(Xa.T : ℝ))) := by
  unfold Gf WSk
  rw [if_pos hx]
  have hnn : 0 < X.nfac (Xa.Fp + Xa.T • Xa.L) x := nfac_pos_of_mem_dom hx _
  have hexp : Real.exp (-phla X (Xa.Fp + Xa.T • Xa.L) x) = X.nfac (Xa.Fp + Xa.T • Xa.L) x ^ 2 := by
    unfold phla
    rw [show -(-2 * Real.log (X.nfac (Xa.Fp + Xa.T • Xa.L) x)) =
      Real.log (X.nfac (Xa.Fp + Xa.T • Xa.L) x) + Real.log (X.nfac (Xa.Fp + Xa.T • Xa.L) x) by ring,
      Real.exp_add, Real.exp_log hnn]
    ring
  have hp : X.pnorm (Xa.Fp + Xa.T • Xa.L) g x ^ 2 = ‖g x‖ ^ 2 * X.nfac (Xa.Fp + Xa.T • Xa.L) x ^ 2 := by
    show (‖g x‖ * X.nfac (Xa.Fp + Xa.T • Xa.L) x) ^ 2 = _
    ring
  have hW : 0 < ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 := by
    obtain ⟨k, hk⟩ := Xa.w_nz x hx
    have hk' : 0 < X.pnorm Xa.L (Xa.w k) x ^ 2 := by
      have : 0 < X.pnorm Xa.L (Xa.w k) x := mul_pos (norm_pos_iff.mpr hk) (nfac_pos_of_mem_dom hx _)
      positivity
    exact lt_of_lt_of_le hk' (Finset.single_le_sum (f := fun j => X.pnorm Xa.L (Xa.w j) x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have hS0 : 0 ≤ ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [hexp, hp, ENNReal.ofReal_rpow_of_pos hW]
  set W := ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 with hWd
  set S := ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 with hSd
  set n := X.nfac (Xa.Fp + Xa.T • Xa.L) x with hnd
  have hS : 0 < S := by
    rcases hS0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hK
      linarith
  have hT : (1 / 2 : ℝ) ≤ (Xa.T : ℝ) := by
    have h1 : 1 ≤ Xa.T := by
      have := Xa.T_ge
      have := Xa.n_ge
      nlinarith
    have : (1 : ℝ) ≤ (Xa.T : ℝ) := by exact_mod_cast h1
    linarith
  have hratio : 1 / (max K 0 + 1) ≤ S / W := by
    rw [div_le_div_iff₀ (by positivity) hW]
    have : K * S ≤ max K 0 * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    nlinarith
  have hA : ENNReal.ofReal (S / W) ^ (-((Xa.T : ℝ) - 1 / 2)) ≤
      ENNReal.ofReal (1 / (max K 0 + 1)) ^ (-((Xa.T : ℝ) - 1 / 2)) :=
    by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) (by linarith))
  rw [ENNReal.ofReal_mul (p := ‖g x‖ ^ 2 * n ^ 2) (by positivity),
    ENNReal.ofReal_mul (p := ‖g x‖ ^ 2) (by positivity)]
  have key := mul_le_mul_of_nonneg_left
    (a := ENNReal.ofReal (‖g x‖ ^ 2) * ENNReal.ofReal (n ^ 2) * ENNReal.ofReal (W ^ (-(Xa.T : ℝ)))) hA
    (by positivity)
  calc _ = ENNReal.ofReal (‖g x‖ ^ 2) * ENNReal.ofReal (n ^ 2) * ENNReal.ofReal (W ^ (-(Xa.T : ℝ))) *
        ENNReal.ofReal (S / W) ^ (-((Xa.T : ℝ) - 1 / 2)) := by ring
    _ ≤ _ := key
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
