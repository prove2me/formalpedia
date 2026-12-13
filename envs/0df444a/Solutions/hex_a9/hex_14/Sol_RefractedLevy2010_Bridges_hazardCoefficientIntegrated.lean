-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hazardCoefficientIntegrated
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:34.579405+00:00
-- url     : https://prove2.me/submissions/a99edaab-2bb2-4c0d-861d-5f74900bcf87

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_5f.hex_71.Thm_RefractedLevy2010_Bridges_hazardKernelExchange

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution (W A : ℝ → ℝ) (δ b r : ℝ)
    (hTail : ∀ y>0,y≠b →
      Real.exp (-r*y)*tailLaplace (deriv W) r b-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*(Real.exp (-r*y)*W z-W (z-y)))-
        Real.exp (-r*b)*(Real.exp (-r*y)*W b-W (b-y))) :
    let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
    let H (z : ℝ) := ∫ y in Ioi (0:ℝ), f z y*A y
    let c (y : ℝ) := if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
    let T (y : ℝ) := (Real.exp (-r*y)*tailLaplace (deriv W) r b-c y)*A y
    IntegrableOn (fun y=>f b y*A y) (Ioi 0) →
    Integrable (fun p : ℝ × ℝ => Real.exp (-r*p.1)*f p.1 p.2*A p.2)
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) →
    IntegrableOn T (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),T y) =
        r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b := by
  intro f H c T hb hI
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let J (y : ℝ) := A y*(∫ z in Ioi b,Real.exp (-r*z)*f z y)
  obtain ⟨_,hJi,hJe⟩ := Bridges.hazardKernelExchange f (fun z=>Real.exp (-r*z)) A
    (volume.restrict (Ioi b)) ν hI
  have he : T =ᵐ[ν] fun y=>r*J y-Real.exp (-r*b)*(f b y*A y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ)),ν.ae_ne b] with y hy hn
    have hh := hTail y hy hn
    have e : Real.exp (-r*y)*tailLaplace (deriv W) r b-c y =
        r*(∫ z in Ioi b,Real.exp (-r*z)*f z y)-Real.exp (-r*b)*f b y := hh
    dsimp only [T]
    rw [e]
    dsimp only [J]
    ring
  refine ⟨((hJi.const_mul r).sub (hb.const_mul (Real.exp (-r*b)))).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub (hJi.const_mul r) (hb.const_mul (Real.exp (-r*b))),
    integral_const_mul,integral_const_mul,hJe]
