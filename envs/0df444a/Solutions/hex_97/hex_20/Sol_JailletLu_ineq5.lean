-- Prove2me | solution 1 for JailletLu.ineq5
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T13:55:27.243259+00:00
-- url     : https://prove2.me/submissions/8f93c2d1-8397-48a1-8945-9a3cc3015b79

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

import Definitions.hex_83.hex_36.Def_JailletLu_h

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

open JailletLu

private theorem jl_integral (y x : ℝ) :
    h y x = y * (∫ t in (0 : ℝ)..1, Real.exp ((x-y)*t-x)) := by
  by_cases he : x = y
  · subst x
    simp [h, intervalIntegral.integral_const, smul_eq_mul]
  · have hn : x-y ≠ 0 := sub_ne_zero.mpr he
    have hd (t : ℝ) :
        HasDerivAt (fun t : ℝ => Real.exp ((x-y)*t-x)/(x-y))
          (Real.exp ((x-y)*t-x)) t := by
      have ha : HasDerivAt (fun t : ℝ => (x-y)*t-x) (x-y) t := by
        simpa using ((hasDerivAt_id t).const_mul (x-y)).sub_const x
      have hh := ha.exp.div_const (x-y)
      have hv : Real.exp ((x-y)*t-x) * (x-y) / (x-y) = Real.exp ((x-y)*t-x) := by
        field_simp
      rw [hv] at hh
      exact hh
    have hi : IntervalIntegrable (fun t : ℝ => Real.exp ((x-y)*t-x)) volume 0 1 :=
      (show Continuous (fun t : ℝ => Real.exp ((x-y)*t-x)) by fun_prop).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
    simp only [h, if_neg he, mul_one, mul_zero, zero_sub]
    rw [show x-y-x = -y by ring]
    field_simp [hn, sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

private theorem jl_convex (y : ℝ) (hy : 0 ≤ y) : ConvexOn ℝ univ (h y) := by
  refine ⟨convex_univ, ?_⟩
  intro a ha b hb u v hu hv huv
  simp only [smul_eq_mul]
  rw [jl_integral y (u*a+v*b), jl_integral y a, jl_integral y b]
  let f := fun t : ℝ => Real.exp ((a-y)*t-a)
  let g := fun t : ℝ => Real.exp ((b-y)*t-b)
  let k := fun t : ℝ => Real.exp ((u*a+v*b-y)*t-(u*a+v*b))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hk : Continuous k := by dsimp [k]; fun_prop
  change y * (∫ t in (0:ℝ)..1, k t) ≤
    u*(y*(∫ t in (0:ℝ)..1, f t)) + v*(y*(∫ t in (0:ℝ)..1, g t))
  have hpoint (t : ℝ) : k t ≤ u*f t + v*g t := by
    dsimp [k,f,g]
    have he : (u*a+v*b-y)*t-(u*a+v*b) =
        u*((a-y)*t-a)+v*((b-y)*t-b) := by
      calc
        _ = (u*a+v*b-(u+v)*y)*t-(u*a+v*b) := by rw [huv, one_mul]
        _ = _ := by ring
    rw [he]
    simpa only [smul_eq_mul] using
      convexOn_exp.2 (mem_univ ((a-y)*t-a)) (mem_univ ((b-y)*t-b)) hu hv huv
  calc
    _ ≤ y * (∫ t in (0:ℝ)..1, u*f t+v*g t) := by
      apply mul_le_mul_of_nonneg_left _ hy
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hk.intervalIntegrable 0 1)
        (((continuous_const.mul hf).add (continuous_const.mul hg)).intervalIntegrable 0 1)
        (fun t _ => hpoint t)
    _ = _ := by
      have hsum := intervalIntegral.integral_add (μ := volume)
        (f := fun t : ℝ => u * f t) (g := fun t : ℝ => v * g t)
        ((continuous_const.mul hf).intervalIntegrable 0 1)
        ((continuous_const.mul hg).intervalIntegrable 0 1)
      rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring

private theorem jl_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt (h y) ((1-Real.exp (-y))/y-1) 0 := by
  have ha : HasDerivAt (fun z : ℝ => Real.exp (-z)-Real.exp (-y)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.exp).sub_const (Real.exp (-y))
  have hb : HasDerivAt (fun z : ℝ => y-z) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub y
  have hc := (ha.div hb (by simpa using ne_of_gt hy)).const_mul y
  have he : (fun z : ℝ => y * ((Real.exp (-z)-Real.exp (-y))/(y-z))) =ᶠ[𝓝 (0:ℝ)] h y := by
    filter_upwards [eventually_ne_nhds (ne_of_lt hy)] with z hz
    simp only [h, if_neg hz]
    ring
  have hcc := hc.congr_of_eventuallyEq he.symm
  have hv : y * ((-1 * (y - 0) - (Real.exp (-0) - Real.exp (-y)) * -1) / (y - 0) ^ 2) = (1-Real.exp (-y))/y-1 := by
    simp only [sub_zero, neg_zero, Real.exp_zero]
    field_simp [ne_of_gt hy]
    <;> ring
  rw [hv] at hcc
  exact hcc

theorem solution (y x : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    h y 0 - h y x ≤ -x * deriv (h y) 0 ∧ -x * deriv (h y) 0 ≤ Real.exp (-1) * x := by
  by_cases hx : x = 0
  · subst x
    simp
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
  have hd := jl_deriv y hypos
  have hs := (jl_convex y hy0).le_slope_of_hasDerivAt (mem_univ (0:ℝ))
    (mem_univ x) hxpos hd
  rw [slope_def_field, sub_zero] at hs
  have hfirst := (le_div_iff₀ hxpos).mp hs
  have he : Real.exp (-y) ≤ y * Real.exp (-1) + (1-y) := by
    have hh := convexOn_exp.2 (mem_univ (-1:ℝ)) (mem_univ (0:ℝ))
      hy0 (sub_nonneg.mpr hy1) (show y+(1-y)=1 by ring)
    simpa [smul_eq_mul, mul_neg, mul_comm, add_comm] using hh
  have hq : 1-Real.exp (-1) ≤ (1-Real.exp (-y))/y := by
    apply (le_div_iff₀ hypos).2
    nlinarith [he]
  rw [hd.deriv]
  constructor
  · nlinarith [hfirst]
  · have hbound : 1-(1-Real.exp (-y))/y ≤ Real.exp (-1) := by linarith
    calc
      _ = x*(1-(1-Real.exp (-y))/y) := by ring
      _ ≤ x*Real.exp (-1) := mul_le_mul_of_nonneg_left hbound hx0
      _ = _ := mul_comm _ _

#print axioms solution
