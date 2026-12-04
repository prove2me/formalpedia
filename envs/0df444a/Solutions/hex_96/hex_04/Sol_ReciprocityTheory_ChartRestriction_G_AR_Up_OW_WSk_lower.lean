-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.WSk_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:07:33.265732+00:00
-- url     : https://prove2.me/submissions/338824d3-d08c-4bef-8ba9-07697bbf4438

import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_a7.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfB
import Theorems.hex_5b.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_nonneg
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_44.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sum_pnorm_sq
import Theorems.hex_1a.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sumw_pos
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
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution (Xa : ArchInM X) (Fl : FlatM X Xa) :
    WLower X (Xa.Fp + Xa.T • Xa.L) (WSk X Xa Fl) := by
  have hT1 : (1 : ℝ) ≤ Xa.T := by
    have h1 := Xa.T_ge
    have h2 := Xa.n_ge
    exact_mod_cast (by nlinarith : 1 ≤ Xa.T)
  choose Cw hCw using fun k => (Xa.w_van k).1.1.2
  choose Cs hCs using fun k => (Fl.s_van k).1.1.2
  set u : ℝ := (Xa.T : ℝ) - 1 / 2 with hu
  have hu0 : 0 < u := by linarith
  set Mw : ℝ := ∑ k, max (Cw k) 0 ^ 2 + 1 with hMw
  set Ms : ℝ := ∑ k, max (Cs k) 0 ^ 2 + 1 with hMs
  have hMw0 : 0 < Mw := by positivity
  have hMs0 : 0 < Ms := by positivity
  refine ⟨Mw ^ (-(1 / 2 : ℝ)) * (Ms ^ u)⁻¹, by positivity, fun x hx => ?_⟩
  have hSwM : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 ≤ Mw := by
    have : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 ≤ ∑ k, max (Cw k) 0 ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (pnorm_nonneg _ _ _)
        ((hCw k x hx).trans (le_max_left _ _)) 2
    linarith
  have hSsM : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 ≤ Ms := by
    have : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 ≤ ∑ k, max (Cs k) 0 ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (pnorm_nonneg _ _ _)
        ((hCs k x hx).trans (le_max_left _ _)) 2
    linarith
  have hSw : 0 < ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 := by
    rw [sum_pnorm_sq X _ _ hx]
    exact mul_pos (sumw_pos Xa hx) (Real.exp_pos _)
  have hSs0 : 0 ≤ ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  set Sw := ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 with hSwd
  set Ss := ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 with hSsd
  set e := Real.exp (-phla X (Xa.Fp + Xa.T • Xa.L) x) with he
  have he0 : 0 < e := Real.exp_pos _
  simp only [WSk, if_pos hx]
  rw [← hSwd, ← hSsd, ← he]
  rcases hSs0.eq_or_lt with hS | hS
  · rw [← hS, zero_div, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero (ENNReal.ofReal_pos.mpr he0).ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hSw) ENNReal.ofReal_ne_top).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hSw, ENNReal.ofReal_rpow_of_pos (div_pos hS hSw),
      ← ENNReal.ofReal_mul he0.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have eq : Sw ^ (-(Xa.T : ℝ)) * (Ss / Sw) ^ (-u) = Sw ^ (-(1 / 2 : ℝ)) * (Ss ^ u)⁻¹ := by
      have hsplit : Sw ^ u = Sw ^ (Xa.T : ℝ) * Sw ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hSw]
        congr 1
      rw [Real.rpow_neg hSw.le, Real.rpow_neg (div_pos hS hSw).le, Real.div_rpow hS.le hSw.le,
        inv_div, hsplit]
      have h1 : 0 < Sw ^ (Xa.T : ℝ) := Real.rpow_pos_of_pos hSw _
      have h2 : 0 < Ss ^ u := Real.rpow_pos_of_pos hS _
      field_simp
    have hA : Mw ^ (-(1 / 2 : ℝ)) ≤ Sw ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hSw hSwM (by norm_num)
    have hB : (Ms ^ u)⁻¹ ≤ (Ss ^ u)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hS _) (Real.rpow_le_rpow hS.le hSsM hu0.le)
    have hC : Mw ^ (-(1 / 2 : ℝ)) * (Ms ^ u)⁻¹ ≤ Sw ^ (-(1 / 2 : ℝ)) * (Ss ^ u)⁻¹ :=
      mul_le_mul hA hB (by positivity) (by positivity)
    calc Mw ^ (-(1 / 2 : ℝ)) * (Ms ^ u)⁻¹ * e ≤ Sw ^ (-(1 / 2 : ℝ)) * (Ss ^ u)⁻¹ * e :=
          mul_le_mul_of_nonneg_right hC he0.le
      _ = e * Sw ^ (-(Xa.T : ℝ)) * (Ss / Sw) ^ (-u) := by rw [mul_assoc e, eq]; ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
