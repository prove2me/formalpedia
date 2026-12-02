-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.subMeanLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:42.71416+00:00
-- url     : https://prove2.me/submissions/8243494a-9062-4268-9444-0ee94d02921e

import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_5d.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfE
import Theorems.hex_fb.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_idF_mem
import Theorems.hex_cc.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_rmul_idF
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_idF
import Theorems.hex_e2.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_contAt
import Theorems.hex_30.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_ball_int_bound
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_57.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_diff_cpt
import Theorems.hex_9c.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_good_ball
import Theorems.hex_49.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_isOpenDom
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
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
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
theorem _root_.solution (hLU : LUStatement (E := E)) : SubMeanLocStatement (E := E) := by
  intro r X la ρ hρ hρ1 x hx hxo
  obtain ⟨R0, hR0, hgood⟩ := good_ball X la
  have hR : 0 < min R0 ρ := lt_min hR0 hρ
  obtain ⟨Δ, zOf, bOf, hΔ, -, hz, hb, hdec, hinv⟩ := hLU r X x hxo
  have hx0 : (0 : V (nd X)) ∈ OmF X x := by
    show cpt X x 0 ∈ X.dom
    rw [cpt_zero]; exact hx
  obtain ⟨hΔx, hzx, hbx⟩ := hinv 0 hx0 (idF X) (idF_mem X)
  rw [rmul_idF, cpt_zero] at hΔx hzx hbx
  have hOo : IsOpen {y | y ∈ X.dom ∧ Δ y ≠ 0} :=
    (isOpenDom X).inter (isOpen_ne_fun hΔ.continuous continuous_const)
  have hxO : x ∈ {y | y ∈ X.dom ∧ Δ y ≠ 0} := ⟨hx, hΔx⟩
  have hzc : ContinuousAt zOf x := hz.continuousOn.continuousAt (hOo.mem_nhds hxO)
  have hbc : ContinuousAt (fun y => bchar la (bOf y)) x := by
    have h := bchar_contAt X la
    rw [← hbx] at h
    exact h.comp (hb.continuousOn.continuousAt (hOo.mem_nhds hxO))
  have e1 : ∀ᶠ y in 𝓝 x, y ∈ {y | y ∈ X.dom ∧ Δ y ≠ 0} := hOo.mem_nhds hxO
  have e2 : ∀ᶠ y in 𝓝 x, ‖zOf y‖ < min R0 ρ / 2 :=
    hzc.norm.eventually_lt continuousAt_const (by rw [hzx, norm_zero]; positivity)
  have e3 : ∀ᶠ y in 𝓝 x, ‖bchar la (bOf y)‖ < 2 :=
    hbc.norm.eventually_lt continuousAt_const (by rw [hbx, bchar_idF, norm_one]; norm_num)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  set v := volume (Metric.ball (0 : V (nd X)) (min R0 ρ / 2)) with hv
  have hvpos : v ≠ 0 := (Metric.measure_ball_pos volume _ (by positivity)).ne'
  have hvtop : v ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ε, hε, ENNReal.ofReal 4 * v⁻¹ * ENNReal.ofReal 4,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hvpos))) ENNReal.ofReal_lt_top, fun P hP y hy => ?_⟩
  obtain ⟨⟨hyd, hΔy⟩, hzy, hby⟩ := hall y hy
  obtain ⟨hzO, hbB, hyeq⟩ := hdec y hyd hΔy
  have hPy : P y = bchar la (bOf y) * P (cpt X x (zOf y)) := by
    conv_lhs => rw [hyeq]
    exact hP.2 _ hzO _ hbB
  have hsub : Metric.ball (zOf y) (min R0 ρ / 2) ⊆ Metric.ball (0 : V (nd X)) (min R0 ρ) := by
    intro w hw
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - zOf y) + zOf y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - zOf y‖ + ‖zOf y‖ := norm_add_le _ _
      _ < min R0 ρ / 2 + min R0 ρ / 2 := add_lt_add hw hzy
      _ = min R0 ρ := by ring
  obtain ⟨hmemB, hint⟩ := ball_int_bound X la hgood hx hxo P
  have hu : DifferentiableOn ℂ (fun w => P (cpt X x w)) (Metric.ball (zOf y) (min R0 ρ / 2)) :=
    hP.1.comp (diff_cpt X x).differentiableOn fun w hw => (hmemB (hsub hw)).2
  have hmv := ReciprocityTheory.L2DbarEstimates.C.mv (nd X) (zOf y) (min R0 ρ / 2) (fun w => P (cpt X x w)) (fun _ => 1)
    hu measurable_const
  simp only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ] at hmv
  rw [Measure.addHaar_ball_center] at hmv
  have hle : ‖P (cpt X x (zOf y))‖ₑ ^ 2 ≤
      v⁻¹ * ∫⁻ w in Metric.ball (zOf y) (min R0 ρ / 2), ‖P (cpt X x w)‖ₑ ^ 2 := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hvpos) (Or.inl hvtop)]
    exact hmv
  have hbb : ‖bchar la (bOf y)‖ₑ ^ 2 ≤ ENNReal.ofReal 4 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (bchar la (bOf y))])
  calc ‖P y‖ₑ ^ 2 = ‖bchar la (bOf y)‖ₑ ^ 2 * ‖P (cpt X x (zOf y))‖ₑ ^ 2 := by
        rw [hPy, enorm_mul, mul_pow]
    _ ≤ ENNReal.ofReal 4 * (v⁻¹ * (ENNReal.ofReal 4 * ∫⁻ w in Bset X x ρ,
          ‖P (cpt X x w)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w))))) := by
        refine mul_le_mul' hbb (hle.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
        exact (lintegral_mono_set hsub).trans hint
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
