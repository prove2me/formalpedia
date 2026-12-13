-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedJumpHazardBelowThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:07:49.828658+00:00
-- url     : https://prove2.me/submissions/9fd67f93-c2b3-4bf4-8bc7-d0df8ed08bda

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a9.hex_14.Thm_RefractedLevy2010_Bridges_hazardCoefficientIntegrated

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution (W V A : ℝ → ℝ) (δ b r x : ℝ) (hxb : x≤b)
    (hW0 : ∀ z<0,W z=0) (hV0 : ∀ z<0,V z=0)
    (hTail : ∀ y>0,y≠b →
      Real.exp (-r*y)*tailLaplace (deriv W) r b-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*(Real.exp (-r*y)*W z-W (z-y)))-
        Real.exp (-r*b)*(Real.exp (-r*y)*W b-W (b-y))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ), f z y*A y
    tailLaplace (deriv W) r b≠0 →
    IntegrableOn (fun y=>f b y*A y) (Ioi 0) →
    IntegrableOn (fun y=>f x y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn (fun y=>downDensity W V δ b r x y*A y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y) =
      H x - (w W V δ b x 0)/tailLaplace (deriv W) r b*
        (r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b) := by
  intro f H hDen hb hx hI
  let D := tailLaplace (deriv W) r b
  let c (y : ℝ) := if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun s => deriv W (s-y)) r b
  let T (y : ℝ) := (Real.exp (-r*y)*D-c y)*A y
  have hw (y : ℝ) : w W V δ b x y=W (x-y) := by
    have hZ : (∫ z in b..x,V (x-z)*deriv W (z-y))=0 := by
      rw [intervalIntegral.integral_of_ge hxb,neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
      change V (x-z)*deriv W (z-y)=0
      rw [hV0 _ (sub_neg.mpr hz.1),zero_mul]
    simp [w,hZ]
  have hK (y : ℝ) (hy : y≠b) : kernel W V δ b x y=W (x-y) := by
    by_cases H : b≤y
    · rw [kernel,if_pos H]
      have h : x<y := hxb.trans_lt (lt_of_le_of_ne H hy.symm)
      rw [hV0 _ (sub_neg.mpr h),hW0 _ (sub_neg.mpr h)]
    · simp [kernel,H,hw]
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let a := w W V δ b x 0/D
  have hEq : (fun y=>downDensity W V δ b r x y*A y) =ᵐ[ν] fun y=>f x y*A y-a*T y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ)),ν.ae_ne b] with y hy hyb
    simp only [downDensity,if_pos (mem_Ioi.mp hy).le,hK y hyb]
    change (a*c y-W (x-y))*A y = f x y*A y-a*T y
    dsimp only [f,T,a]
    field_simp [show D≠0 from hDen]
    rw [hw 0,sub_zero]
    ring
  obtain ⟨hT,hE⟩ := Bridges.hazardCoefficientIntegrated W A δ b r hTail hb hI
  refine ⟨(hx.sub (hT.const_mul a)).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_sub hx (hT.const_mul a),integral_const_mul,hE]
