-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.derivativeGrowthFromLaplacePole
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:49.577803+00:00
-- url     : https://prove2.me/submissions/a08e6554-e673-424f-a459-9cd8c5417d1b

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (α : ℝ) (hα : 0 < α)
    (hN : ∀ x ≥ (0 : ℝ), 0 ≤ W x) (hM : MonotoneOn W (Ici 0))
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hConv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hInt : ∀ s > α, IntegrableOn (fun x : ℝ => Real.exp (-s*x)*W x) (Ioi 0))
    (hPole : ∀ C : ℝ, ∃ s > α, C < ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) :
    Tendsto (deriv W) atTop atTop ∧ ∃ c > (0 : ℝ), StrictMonoOn (deriv W) (Ioi c) := by
  let f := deriv W
  have hRise : ∃ t > (1 : ℝ), f 1 < f t := by
    by_contra! h
    let B := max (f 1) 0
    have hB : 0 ≤ B := le_max_right _ _
    have hEnv (x : ℝ) (hx : 0 ≤ x) : W x ≤ W 1 + B*x := by
      by_cases hx1 : x ≤ 1
      · exact (hM hx (by norm_num) hx1).trans (le_add_of_nonneg_right (mul_nonneg hB hx))
      · have hx1' : 1 < x := lt_of_not_ge hx1
        obtain ⟨y, hy, hyD⟩ := exists_deriv_eq_slope W hx1'
          (fun z hz => (hD z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt)
          (fun z hz => (hD z (zero_lt_one.trans hz.1)).differentiableWithinAt)
        have hle : (W x-W 1)/(x-1) ≤ B := hyD ▸ ((h y hy.1).trans (le_max_left _ _))
        have hle' := (div_le_iff₀ (sub_pos.mpr hx1')).mp hle
        linarith
    let β := α/2
    have hβ : 0 < β := half_pos hα
    let A := W 1+B/β
    have hA : 0 ≤ A := add_nonneg (hN 1 (by norm_num)) (div_nonneg hB hβ.le)
    have hExpEnv (x : ℝ) (hx : 0 ≤ x) : W x ≤ A*Real.exp (β*x) := by
      have hxE := Real.add_one_le_exp (β*x)
      have hd : β*x ≤ Real.exp (β*x) := by linarith
      have hBmul := mul_le_mul_of_nonneg_left hd (div_nonneg hB hβ.le)
      have hh : B/β*(β*x) = B*x := by field_simp [hβ.ne']
      rw [hh] at hBmul
      have h1e : 1 ≤ Real.exp (β*x) := Real.one_le_exp_iff.mpr (mul_nonneg hβ.le hx)
      have hWe := mul_le_mul_of_nonneg_left h1e (hN 1 (by norm_num))
      dsimp [A]
      linarith [hEnv x hx]
    have hDomI : IntegrableOn (fun x : ℝ => A*Real.exp (-β*x)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hβ).const_mul A
    obtain ⟨s, hs, hBig⟩ := hPole (∫ x in Ioi (0 : ℝ), A*Real.exp (-β*x))
    have hLe := setIntegral_mono_on (hInt s hs) hDomI (measurableSet_Ioi (a := (0 : ℝ)))
      (fun x (hx : 0 < x) => by
        calc
          _ ≤ Real.exp (-s*x)*(A*Real.exp (β*x)) :=
            mul_le_mul_of_nonneg_left (hExpEnv x hx.le) (Real.exp_pos _).le
          _ = A*Real.exp ((β-s)*x) := by
            rw [show (β-s)*x = -s*x + β*x by ring, Real.exp_add]
            ring
          _ ≤ A*Real.exp (-β*x) := by
            gcongr
            dsimp [β]
            nlinarith [mul_pos (sub_pos.mpr hs) hx])
    exact hBig.not_ge hLe
  obtain ⟨t, ht, hft⟩ := hRise
  let m := (f t-f 1)/(t-1)
  have hm : 0 < m := div_pos (sub_pos.mpr hft) (sub_pos.mpr ht)
  have hlin (y : ℝ) (hy : t < y) : f t + m*(y-t) ≤ f y := by
    have H := hConv.slope_mono_adjacent (x := 1) (y := t) (z := y)
      (by norm_num : (1 : ℝ) ∈ Ioi 0) (show y ∈ Ioi 0 from zero_lt_one.trans (ht.trans hy)) ht hy
    change m ≤ (f y-f t)/(y-t) at H
    linarith [(le_div_iff₀ (sub_pos.mpr hy)).mp H]
  have hTail : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro N
    let y0 := max (t+1) (t+(N-f t)/m)
    filter_upwards [eventually_ge_atTop y0] with y hy
    have hyt : t < y := by
      have H := (le_max_left (t+1) (t+(N-f t)/m)).trans hy
      linarith
    have hny := (le_max_right (t+1) (t+(N-f t)/m)).trans hy
    have hdiv : (N-f t)/m ≤ y-t := by linarith
    linarith [hlin y hyt, (div_le_iff₀ hm).mp hdiv]
  refine ⟨hTail,t,zero_lt_one.trans ht,?_⟩
  intro x hx y hy hxy
  have hx' : t < x := hx
  have hy' : 0 < y := zero_lt_one.trans (ht.trans (hx'.trans hxy))
  have hsxt := hConv.slope_mono_adjacent (x := 1) (y := t) (z := x)
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (zero_lt_one.trans (ht.trans hx')) ht hx'
  have hsxy := hConv.slope_mono_adjacent (x := t) (y := x) (z := y)
    (zero_lt_one.trans ht) hy' hx' hxy
  have hSlope : m ≤ (f y-f x)/(y-x) := hsxt.trans hsxy
  have hm' := mul_pos hm (sub_pos.mpr hxy)
  linarith [(le_div_iff₀ (sub_pos.mpr hxy)).mp hSlope]
