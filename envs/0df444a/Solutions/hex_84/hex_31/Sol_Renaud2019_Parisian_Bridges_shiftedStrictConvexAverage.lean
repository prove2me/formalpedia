-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedStrictConvexAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:30.255935+00:00
-- url     : https://prove2.me/submissions/51409b5f-45f3-4223-90f1-ec5b98c56b63

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ν : Measure ℝ) (c : ℝ)
    (hν : ∀ᵐ y ∂ν, 0 < y)
    (hmass : 0 < ν (Ioi (max 0 c)))
    (hf : ∀ x > 0, 0 < f x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hMono : StrictMonoOn f (Ioi c))
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν) :
    StrictConvexOn ℝ (Ici 0) (fun x => ∫ y, f (x+y) ∂ν) ∧
    StrictMonoOn (fun x => ∫ y, f (x+y) ∂ν) (Ioi (max 0 c)) := by
  let A (x : ℝ) := ∫ y, f (x+y) ∂ν
  have intStrict {u v : ℝ → ℝ} (hu : Integrable u ν) (hv : Integrable v ν)
      (hle : ∀ᵐ y ∂ν, u y ≤ v y)
      (hlt : ∀ y > max 0 c, u y < v y) : (∫ y, u y ∂ν) < ∫ y, v y ∂ν := by
    have H := (integral_pos_iff_support_of_nonneg_ae
      (hle.mono fun y hy => sub_nonneg.mpr hy) (hv.sub hu)).2
    have hs : Ioi (max 0 c) ⊆ Function.support (v-u) := by
      intro y hy
      exact (sub_pos.mpr (hlt y hy)).ne'
    have hPos := H (lt_of_lt_of_le hmass (measure_mono hs))
    rw [integral_sub hv hu] at hPos
    exact sub_pos.mp hPos
  refine ⟨⟨convex_Ici 0, ?_⟩, ?_⟩
  · intro x hx z hz hxz a b ha hb hab
    have hx0 : 0 ≤ x := hx
    have hz0 : 0 ≤ z := hz
    let d := a*x+b*z
    have hd : 0 ≤ d := add_nonneg (mul_nonneg ha.le hx0) (mul_nonneg hb.le hz0)
    let u (y : ℝ) := f (d+y)
    let v (y : ℝ) := a*f (x+y)+b*f (z+y)
    have hpx (y : ℝ) (hy : 0 < y) : u y ≤ f (x+y)^a*f (z+y)^b := by
      have hxy : 0 < x+y := by linarith
      have hzy : 0 < z+y := by linarith
      have hdy : 0 < d+y := by linarith
      have hcc : a*(x+y)+b*(z+y) = d+y := by
        dsimp [d]
        calc _ = a*x+b*z+(a+b)*y := by ring
             _ = _ := by rw [hab, one_mul]
      have hh := hlog.2 (mem_Ioi.mpr hxy) (mem_Ioi.mpr hzy) ha.le hb.le hab
      simp only [smul_eq_mul] at hh
      rw [hcc] at hh
      have hh' := (Real.log_le_iff_le_exp (hf _ hdy)).mp hh
      simpa only [u, Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul,
        Real.exp_log (hf _ hxy), Real.exp_log (hf _ hzy)] using hh'
    have hi := intStrict (hI d hd) (((hI x hx0).const_mul a).add ((hI z hz0).const_mul b))
      (hν.mono fun y hy => (hpx y hy).trans
        (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
          (hf _ (by linarith)).le (hf _ (by linarith)).le hab))
      (fun y hy => by
        have hy' : 0 < y := lt_of_le_of_lt (le_max_left 0 c) hy
        have hcy : c < y := lt_of_le_of_lt (le_max_right 0 c) hy
        have he : f (x+y) ≠ f (z+y) := fun h =>
          hxz (add_right_cancel
            (hMono.injOn (show x+y ∈ Ioi c by change c < x+y; linarith)
              (show z+y ∈ Ioi c by change c < z+y; linarith) h))
        exact (hpx y hy').trans_lt ((Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ha hb
          (hf _ (by linarith)).le (hf _ (by linarith)).le hab).mpr he))
    change (∫ y, u y ∂ν) < ∫ y, v y ∂ν at hi
    have hvEq : (∫ y, v y ∂ν) = a*A x+b*A z := by
      dsimp [v,A]
      rw [integral_add ((hI x hx0).const_mul a) ((hI z hz0).const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hvEq] at hi
    exact hi
  · intro x hx z hz h
    have hx0 : 0 ≤ x := (lt_of_le_of_lt (le_max_left 0 c) hx).le
    have hz0 : 0 ≤ z := (hx0.trans h.le)
    have hpoint (y : ℝ) (hy : 0 < y) : f (x+y) < f (z+y) := by
      have hcx : c < x := lt_of_le_of_lt (le_max_right 0 c) hx
      exact hMono (show c < x+y by linarith) (show c < z+y by linarith) (add_lt_add_left h y)
    exact intStrict (hI x hx0) (hI z hz0) (hν.mono fun y hy => (hpoint y hy).le)
      (fun y hy => hpoint y (lt_of_le_of_lt (le_max_left 0 c) hy))
