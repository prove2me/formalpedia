-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.derivative_limit_from_uniform_secants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:14:00.147408+00:00
-- url     : https://prove2.me/submissions/a1ec309a-d474-4321-83da-00efc64eed4b

import Theorems.hex_5b.hex_f8.Thm_LoeffenRenaud2010_Bridges_sequence_limit_from_convergent_approximants
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (g : ℕ → ℝ)
    (x r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hF : ∀ y, |y-x| < r → Tendsto (fun n => f n y) atTop (𝓝 (F y)))
    (hE : ∀ n y, y ≠ x → |y-x| < r → |slope (f n) x y - g n| ≤ M*|y-x|) :
    ∃ s : ℝ, Tendsto g atTop (𝓝 s) ∧ HasDerivAt F s x := by
  have hfx := hF x (by simpa)
  have hsl (y : ℝ) (hy : |y-x| < r) :
      Tendsto (fun n => slope (f n) x y) atTop (𝓝 (slope F x y)) := by
    simp only [slope_def_field]
    exact ((hF y hy).sub hfx).div_const _
  have hM1 : 0 < M+1 := by linarith
  obtain ⟨s,hs⟩ := LoeffenRenaud2010.Bridges.sequence_limit_from_convergent_approximants g (fun ε hε => by
    let d := min (r/2) (ε/(M+1))
    have hd : 0 < d := lt_min (by positivity) (div_pos hε hM1)
    have hrd : |x+d-x| < r := by
      rw [show x+d-x=d by ring,abs_of_pos hd]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨fun n => slope (f n) x (x+d),slope F x (x+d),hsl (x+d) hrd,?_⟩
    intro n
    rw [dist_comm,Real.dist_eq]
    have HH := hE n (x+d) (by linarith) hrd
    rw [show x+d-x=d by ring,abs_of_pos hd] at HH
    have H := (le_div_iff₀ hM1).1 (min_le_right (r/2) (ε/(M+1)))
    exact HH.trans (by change d*(M+1) ≤ ε at H; nlinarith))
  refine ⟨s,hs,?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ y in 𝓝[≠] x, |slope F x y - s| ≤ M*|y-x| := by
    have hm : ∀ᶠ y in 𝓝[≠] x, |y-x| < r := nhdsWithin_le_nhds
      ((continuousAt_id.sub continuousAt_const).abs (Iio_mem_nhds (show |x-x| < r by simpa)))
    filter_upwards [self_mem_nhdsWithin,hm] with y hy hy'
    have hY : y ≠ x := hy
    exact le_of_tendsto (((hsl y hy').sub hs).abs) (Eventually.of_forall (fun n => hE n y hY hy'))
  have hzero : Tendsto (fun y : ℝ => M*|y-x|) (𝓝[≠] x) (𝓝 0) := by
    have H : ContinuousAt (fun y : ℝ => M*|y-x|) x := by fun_prop
    simpa using (show Tendsto (fun y : ℝ => M*|y-x|) (𝓝[≠] x) (𝓝 (M*|x-x|)) from H.continuousWithinAt)
  have H := squeeze_zero' (Eventually.of_forall (fun y => abs_nonneg (slope F x y-s))) hev hzero
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(tendsto_order.1 H).2 ε hε] with y hy
  simpa only [Real.dist_eq] using hy
