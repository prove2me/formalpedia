-- Prove2me | solution 1 for Noba2018.Periodic.pickIntegralAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:46.412585+00:00
-- url     : https://prove2.me/submissions/0a32c5fe-abf1-4120-83cb-80b069d7e733

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic
import Theorems.hex_8d.hex_e2.Thm_Noba2018_Periodic_pickDenominatorUniform

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The finite weighted Bernstein-measure quotient is holomorphic throughout
both relevant half-planes and gives genuine integrable kernels there. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 < t) :
    let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
    AnalyticOnNhd ℂ (fun z => ∫ t, F z t ∂μ) {z | 0 < z.im ∨ 0 < z.re} ∧
    ∀ z : ℂ, 0 < z.im ∨ 0 < z.re → Integrable (F z) μ := by
  let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
  let F' (z : ℂ) (t : ℝ) := (t:ℂ)*(1+(t:ℂ))/(z+(t:ℂ))^2
  let D : Set ℂ := {z | 0 < z.im ∨ 0 < z.re}
  have hD : IsOpen D := (isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_lt continuous_const Complex.continuous_re)
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    have he : Measurable (F z) := by unfold F; fun_prop
    exact he.aestronglyMeasurable
  have hF' (z : ℂ) : AEStronglyMeasurable (F' z) μ := by
    have he : Measurable (F' z) := by unfold F'; fun_prop
    exact he.aestronglyMeasurable
  have hp (z : ℂ) (hz : z ∈ D) : Integrable (F z) μ ∧
      HasDerivAt (fun z => ∫ t, F z t ∂μ) (∫ t, F' z t ∂μ) z := by
    let M := ‖z‖+1
    let zc : ℂ → ℝ := if 0 < z.im then Complex.im else Complex.re
    have hzc : Continuous zc := by
      dsimp [zc]
      split
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have hz0 : 0 < zc z := by
      dsimp [zc]
      split
      · assumption
      · exact hz.resolve_left (by assumption)
    let ε := zc z/2
    have hε : 0 < ε := half_pos hz0
    let U : Set ℂ := {w | ‖w‖ < M ∧ ε < zc w}
    have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const hzc)
    have hzU : z ∈ U := ⟨lt_add_of_pos_right _ zero_lt_one,half_lt_self hz0⟩
    obtain ⟨C,hC,hB⟩ := pickDenominatorUniform M ε hε
    have hden (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : 0 < t) :
        0 < ‖w+(t:ℂ)‖ ∧ 1+t ≤ C*‖w+(t:ℂ)‖ := by
      have hw' : ‖w‖ < M ∧ ε < zc w := hw
      have hzθ : ε ≤ w.im ∨ ε ≤ w.re := by
        by_cases hh : 0 < z.im
        · exact Or.inl (by simpa only [zc,if_pos hh] using hw'.2.le)
        · exact Or.inr (by simpa only [zc,if_neg hh] using hw'.2.le)
      have hx := hB w t hw'.1.le hzθ ht.le
      have hpos : 0 < C*‖w+(t:ℂ)‖ := (add_pos zero_lt_one ht).trans_le hx
      exact ⟨(mul_pos_iff_of_pos_left hC).mp hpos,hx⟩
    have hnorm1 (t : ℝ) (ht : 0 < t) : ‖(1:ℂ)+(t:ℂ)‖ = 1+t := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hI : Integrable (F z) μ := by
      refine (integrable_const (‖z‖*C) (μ := μ)).mono' (hF z) ?_
      filter_upwards [hμ] with t ht
      obtain ⟨hp',hBt⟩ := hden z hzU t ht
      unfold F
      rw [norm_div,norm_mul,hnorm1 t ht]
      exact (div_le_iff₀ hp').2 (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hBt (norm_nonneg z))
    have hderiv (t : ℝ) (ht : 0 < t) (w : ℂ) (hw : w ∈ U) :
        HasDerivAt (fun y => F y t) (F' w t) w := by
      have hn : w+(t:ℂ) ≠ 0 := norm_ne_zero_iff.mp (hden w hw t ht).1.ne'
      have hd := ((hasDerivAt_id w).mul_const (1+(t:ℂ))).div
        ((hasDerivAt_id w).add_const (t:ℂ)) hn
      have he : (1*(1+(t:ℂ))*(w+(t:ℂ))-w*(1+(t:ℂ))*1)/(w+(t:ℂ))^2 = F' w t := by
        unfold F'
        congr 1
        ring
      simp only [id_eq, Pi.div_def] at hd
      rwa [he] at hd
    refine ⟨hI,(hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hzU)
      (Eventually.of_forall hF) hI (hF' z) ?_ (integrable_const (C^2))
      (hμ.mono fun t ht w hw => hderiv t ht w hw)).2⟩
    filter_upwards [hμ] with t ht w hw
    obtain ⟨hp',hBd⟩ := hden w hw t ht
    rw [show ‖F' w t‖ = t*(1+t)/‖w+(t:ℂ)‖^2 by
      unfold F'; rw [norm_div,norm_mul,norm_pow,hnorm1 t ht,Complex.norm_real,Real.norm_of_nonneg ht.le]]
    apply (div_le_iff₀ (pow_pos hp' _)).2
    calc
      t*(1+t) ≤ (1+t)^2 := by nlinarith [sq_nonneg t]
      _ ≤ (C*‖w+(t:ℂ)‖)^2 := pow_le_pow_left₀ (by linarith) hBd _
      _ = _ := by ring
  refine ⟨(Complex.analyticOnNhd_iff_differentiableOn hD).mpr
    (fun z hz => (hp z hz).2.differentiableAt.differentiableWithinAt),fun z hz => (hp z hz).1⟩

