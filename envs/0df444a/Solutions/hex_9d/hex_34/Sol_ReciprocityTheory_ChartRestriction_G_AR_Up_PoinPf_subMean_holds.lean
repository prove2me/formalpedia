-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.subMean_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:43.686325+00:00
-- url     : https://prove2.me/submissions/5991cbcf-9e0f-4e8c-ae26-03de5b2e3206

import Definitions.hex_66.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfC
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Theorems.hex_57.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_diff_cpt
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_66.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_nfac_cpt_orth
import Theorems.hex_f6.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_exp_neg_phla
import Theorems.hex_dc.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_mem_dom
import Theorems.hex_9c.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_good_ball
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
theorem _root_.solution : SubMeanStatement (E := E) := by
  intro r X la ρ hρ hρ1
  obtain ⟨R0, hR0, hgood⟩ := good_ball X la
  set R := min R0 ρ with hR
  have hR0' : 0 < R := lt_min hR0 hρ
  have hvpos : volume (Metric.ball (0 : V (nd X)) R) ≠ 0 := (Metric.measure_ball_pos volume _ hR0').ne'
  have hvtop : volume (Metric.ball (0 : V (nd X)) R) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0 : V (nd X)) R))⁻¹ * ENNReal.ofReal 4,
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hvpos)) ENNReal.ofReal_lt_top,
    fun P hP x hx hxo => ?_⟩
  have hgoodR := fun w (hw : w ∈ Metric.ball (0 : V (nd X)) R) =>
    hgood w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hmem : Metric.ball (0 : V (nd X)) R ⊆ Bset X x ρ := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hgoodR w hw
    exact ⟨lt_of_lt_of_le (mem_ball_zero_iff.1 hw) (min_le_right _ _), cpt_mem_dom X hx hxo h1 h2⟩
  have hu : DifferentiableOn ℂ (fun w => P (cpt X x w)) (Metric.ball 0 R) :=
    hP.comp (diff_cpt X x).differentiableOn fun w hw => (hmem hw).2
  have hmv := ReciprocityTheory.L2DbarEstimates.C.mv (nd X) 0 R (fun w => P (cpt X x w)) (fun _ => 1) hu measurable_const
  simp only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ, cpt_zero] at hmv
  have hpt : ∀ w ∈ Metric.ball (0 : V (nd X)) R, ‖P (cpt X x w)‖ₑ ^ 2 ≤ ENNReal.ofReal 4 *
      (‖P (cpt X x w)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w)))) := by
    intro w hw
    obtain ⟨-, -, h3⟩ := hgoodR w hw
    have hn : X.nfac la (cpt X x w) = nfw X la w := nfac_cpt_orth X la hxo w
    have he : 1 ≤ ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w))) := by
      rw [exp_neg_phla X la (by rw [hn]; linarith), hn, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ‖P (cpt X x w)‖ₑ ^ 2 = ‖P (cpt X x w)‖ₑ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖P (cpt X x w)‖ₑ ^ 2 *
          (ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w)))) := by gcongr
      _ = _ := by ring
  have hint : ∫⁻ z in Metric.ball (0 : V (nd X)) R, ‖P (cpt X x z)‖ₑ ^ 2 ≤ ENNReal.ofReal 4 *
      ∫⁻ w in Bset X x ρ, ‖P (cpt X x w)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w))) := by
    calc ∫⁻ z in Metric.ball (0 : V (nd X)) R, ‖P (cpt X x z)‖ₑ ^ 2
        ≤ ∫⁻ z in Metric.ball (0 : V (nd X)) R, ENNReal.ofReal 4 *
            (‖P (cpt X x z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x z)))) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
      _ = ENNReal.ofReal 4 * ∫⁻ z in Metric.ball (0 : V (nd X)) R,
            ‖P (cpt X x z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x z))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set hmem) zero_le
  have hle : ‖P x‖ₑ ^ 2 ≤ (volume (Metric.ball (0 : V (nd X)) R))⁻¹ *
      ∫⁻ z in Metric.ball (0 : V (nd X)) R, ‖P (cpt X x z)‖ₑ ^ 2 := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hvpos) (Or.inl hvtop)]
    exact hmv
  calc ‖P x‖ₑ ^ 2 ≤ (volume (Metric.ball (0 : V (nd X)) R))⁻¹ * (ENNReal.ofReal 4 *
        ∫⁻ w in Bset X x ρ, ‖P (cpt X x w)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-phla X la (cpt X x w)))) :=
        hle.trans (mul_le_mul_of_nonneg_left hint zero_le)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
