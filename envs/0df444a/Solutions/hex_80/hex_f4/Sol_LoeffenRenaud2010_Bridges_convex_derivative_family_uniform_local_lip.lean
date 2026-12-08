-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.convex_derivative_family_uniform_local_lip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:13:06.481067+00:00
-- url     : https://prove2.me/submissions/f86578e5-e912-40cc-b823-dc318d1c40f8

import Theorems.hex_d0.hex_bb.Thm_LoeffenRenaud2010_Bridges_convex_function_interior_bound_from_integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Metric
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hF : ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)))
    (hreg : ∀ n, ContDiffOn ℝ 1 (F n) (Ioi 0))
    (hconv : ∀ n, ConvexOn ℝ (Ioi 0) (deriv (F n)))
    (hpos : ∀ n x, 0 < x → 0 ≤ deriv (F n) x) :
    ∀ x > 0, ∃ d : ℝ, 0 < d ∧ d < x ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ n y z, y ∈ Icc (x-d) (x+d) → z ∈ Icc (x-d) (x+d) →
        |deriv (F n) y-deriv (F n) z| ≤ M*|y-z| := by
  intro x hx
  let a := x/2
  let b := x+x/2
  let r := x/4
  let d := x/16
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hi (n : ℕ) : ContinuousOn (deriv (F n)) (Icc a b) :=
    ((hreg n).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub
  have hD (n : ℕ) (u : ℝ) (hu : u ∈ Ioi 0) : DifferentiableAt ℝ (F n) u :=
    ((hreg n).differentiableOn (by norm_num) u hu).differentiableAt (Ioi_mem_nhds hu)
  obtain ⟨B,hB⟩ := ((hF b (ha.trans hab)).sub (hF a ha)).bddAbove_range
  have hB' (n : ℕ) : (∫ y in Icc a b, deriv (F n) y) ≤ max 0 B := by
    have H := intervalIntegral.integral_deriv_eq_sub
      (f := F n) (a := a) (b := b) (fun u hu => hD n u (hsub (by simpa only [uIcc_of_le hab.le] using hu)))
      ((hi n).intervalIntegrable_of_Icc hab.le)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,H]
    exact (hB (mem_range_self n)).trans (le_max_right _ _)
  let A := max 0 B/(2*r)
  have hA : 0 ≤ A := div_nonneg (le_max_left _ _) (by positivity)
  have hbsub : ball x r ⊆ Ioi 0 := by
    intro y hy
    have H := (abs_lt.mp (by simpa only [mem_ball,Real.dist_eq] using hy : |y-x| < r)).1
    dsimp [r] at H
    exact mem_Ioi.mpr (by linarith)
  have hAb (n : ℕ) (y : ℝ) (hy : dist y x < r) : |deriv (F n) y| ≤ A := by
    have H := abs_lt.mp (by simpa only [Real.dist_eq] using hy : |y-x| < r)
    have hya : a ≤ y-r := by dsimp [a,r] at *; linarith
    have hyb : y+r ≤ b := by dsimp [b,r] at *; linarith
    have hbnd := LoeffenRenaud2010.Bridges.convex_function_interior_bound_from_integral
      (deriv (F n)) a b y r hr hya hyb ((hconv n).subset hsub (convex_Icc _ _)) (hi n)
      (fun z hz => hpos n z (hsub hz))
    rw [abs_of_nonneg (hpos n y (hbsub hy))]
    apply (le_div_iff₀ (show 0 < 2*r by positivity)).2
    simpa only [mul_comm (deriv (F n) y)] using hbnd.trans (hB' n)
  have hLip n := ((hconv n).subset hbsub (convex_ball x r)).lipschitzOnWith_of_abs_le
    (show 0 < r/2 by positivity) (hAb n)
  have hbox : Icc (x-d) (x+d) ⊆ ball x (r-r/2) := by
    intro y hy
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [r,d] at *
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  refine ⟨d,(by dsimp [d]; positivity),(by dsimp [d]; linarith),2*A/(r/2),by positivity,?_⟩
  intro n y z hy hz
  have H := (hLip n).dist_le_mul y (hbox hy) z (hbox hz)
  simp only [Real.dist_eq] at H
  have hp : 0 ≤ 2*A/(r/2) := by positivity
  rwa [Real.coe_toNNReal _ hp] at H
