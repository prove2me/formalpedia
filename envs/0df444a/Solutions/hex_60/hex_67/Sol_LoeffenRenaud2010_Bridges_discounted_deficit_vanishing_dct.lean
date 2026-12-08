-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discounted_deficit_vanishing_dct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:23:10.161093+00:00
-- url     : https://prove2.me/submissions/c00003af-e5d6-4d26-8bd8-896dd190106b

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (E : Ω → ℝ)
    (hE : Integrable E P)
    (hM : ∀ x ≥ (0 : ℝ), AEStronglyMeasurable (F x) P)
    (hB : ∀ x ≥ (0 : ℝ), ∀ᵐ w ∂P, ‖F x w‖ ≤ E w)
    (a : ℝ) (ha : 0 < a)
    (hD : ∀ᵐ w ∂P, ∀ T : ℝ, 0 ≤ T →
       ∀ᶠ x in atTop, ‖F x w‖ ≤ Real.exp (-a*T) * E w) :
    Tendsto (fun x : ℝ => ∫ w, F x w ∂P) atTop (𝓝 0) := by
  have hp : ∀ᵐ w ∂P, Tendsto (fun x : ℝ => F x w) atTop (𝓝 0) := by
    filter_upwards [hD] with w hw
    have H : Tendsto (fun t : ℝ => Real.exp (-a*t)*E w) atTop (𝓝 0) := by
      have hh : Tendsto (fun t : ℝ => -a*t) atTop atBot := by
        apply tendsto_atBot.2
        intro b
        filter_upwards [eventually_ge_atTop (b/(-a))] with t ht
        calc
          -a*t ≤ -a*(b/(-a)) := mul_le_mul_of_nonpos_left ht (by linarith)
          _ = b := by field_simp [ha.ne']
      simpa only [zero_mul, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hh).mul_const (E w)
    rw [Metric.tendsto_nhds] at H ⊢
    intro ε hε
    obtain ⟨T,hT⟩ := (eventually_atTop.1 ((H ε hε).and (eventually_ge_atTop 0)))
    have h := hT T le_rfl
    filter_upwards [hw T h.2] with x hx
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs] at *
    exact hx.trans_lt (lt_of_le_of_lt (le_abs_self _) h.1)
  have he := tendsto_integral_filter_of_dominated_convergence (μ:=P) (f:=fun _ => (0 : ℝ))
    E ((eventually_ge_atTop 0).mono hM) ((eventually_ge_atTop 0).mono hB) hE hp
  simpa only [integral_zero] using he
