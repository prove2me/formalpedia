-- Prove2me | solution 1 for Kyprianou.Ch06.decayingCharFunAtomless
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:13:17.32758+00:00
-- url     : https://prove2.me/submissions/3581d1f9-432b-4738-a732-dee544dd8f0d

import Theorems.hex_44.hex_89.Thm_Kyprianou_Ch05_atomlessOfVanishingWienerMeanV1
import Theorems.hex_f2.hex_ec.Thm_LefebvreVariations_cesaro_mean_of_vanishing_function
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Complex
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hDecay : Tendsto (charFun Q) atTop (nhds (0 : ℂ))) :
    Q {0} = 0 := by
  let a : ℝ → ℝ := fun u => ‖charFun Q u‖ ^ 2
  have ha : Continuous a := continuous_charFun.norm.pow 2
  have hn : ∀ u : ℝ, 0 ≤ a u := fun u => sq_nonneg _
  have hd : Tendsto a atTop (nhds 0) := by
    simpa [a] using hDecay.norm.pow 2
  have hc := LefebvreVariations.cesaro_mean_of_vanishing_function
    (δ := 0) (p := 1) (a := a) (by norm_num) rfl (fun u _ => hn u) hd
    (fun s _ => by simpa using (ha.integrableOn_Icc (a := 0) (b := s)))
  have hreal : Tendsto (fun s : ℝ => (1 / s) * ∫ u in (0 : ℝ)..s, a u)
      atTop (nhds 0) := by simpa using hc
  have hmean : Tendsto (fun s : ℝ =>
      (∫⁻ u in Icc (0 : ℝ) s, ENNReal.ofReal (a u)) *
        (ENNReal.ofReal s)⁻¹) atTop (nhds 0) := by
    have hh := ENNReal.tendsto_ofReal hreal
    simp only [ENNReal.ofReal_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [intervalIntegral.integral_of_le hs.le, ← integral_Icc_eq_integral_Ioc]
    rw [mul_comm, ENNReal.ofReal_mul]
    · rw [one_div, ENNReal.ofReal_inv_of_pos hs]
      rw [ofReal_integral_eq_lintegral_ofReal ha.integrableOn_Icc]
      exact Eventually.of_forall hn
    · exact integral_nonneg hn
  have heq : ∀ u : ℝ, a u = (∫ x, Real.cos (u * x) ∂Q)^2 +
      (∫ x, Real.sin (u * x) ∂Q)^2 := by
    intro u
    have hi : Integrable (fun x : ℝ => cexp (↑u * ↑x * I)) Q := by
      apply Integrable.of_bound (C := 1)
      · fun_prop
      · filter_upwards [] with x
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hr := Complex.reCLM.integral_comp_comm hi
    have hm := Complex.imCLM.integral_comp_comm hi
    change (∫ x, (cexp (↑u * ↑x * I)).re ∂Q) =
      (∫ x, cexp (↑u * ↑x * I) ∂Q).re at hr
    change (∫ x, (cexp (↑u * ↑x * I)).im ∂Q) =
      (∫ x, cexp (↑u * ↑x * I) ∂Q).im at hm
    simp only [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      add_zero, mul_one, Real.exp_zero, one_mul] at hr hm
    dsimp [a]
    rw [Complex.sq_norm, Complex.normSq_apply, charFun_apply_real, ← hr, ← hm]
    ring
  have hh := Kyprianou.Ch05.atomlessOfVanishingWienerMeanV1 Q id measurable_id
  have hcond : ∀ ε : ℝ≥0∞, 0 < ε → ∃ U0 : ℝ, ∀ U : ℝ, U0 ≤ U →
      (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal
        ((∫ x, Real.cos (u * id x) ∂Q)^2 +
          (∫ x, Real.sin (u * id x) ∂Q)^2)) * (ENNReal.ofReal U)⁻¹ ≤ ε := by
    intro ε hε
    have he := hmean.eventually_le_const hε
    obtain ⟨U0,hU0⟩ := eventually_atTop.1 he
    refine ⟨U0, fun U hU => ?_⟩
    simpa only [heq, id_eq] using hU0 U hU
  have hzero := hh hcond 0
  change Q {x | x = 0} = 0
  exact hzero
