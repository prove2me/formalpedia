-- Prove2me | solution 1 for KLP2012.Bridges.signedSpectralDifferentiation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:20.605148+00:00
-- url     : https://prove2.me/submissions/29ee1937-8511-4ec5-b588-4638162c566d

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (G : ℝ → ℝ) (hm : Measurable G) (b : ℝ)
    (hI : ∀ x>b, IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ)
    (hJ : ∀ x>b, IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ)
    (x : ℝ) (hx : b<x) :
    HasDerivAt (fun y=>∫ t in Ioi (0:ℝ),Real.exp (-y*t)*G t ∂μ)
      (-(∫ t in Ioi (0:ℝ),t*(Real.exp (-x*t)*G t) ∂μ)) x := by
  let a := (b+x)/2
  have ha : b<a := by dsimp [a]; linarith
  have hax : a<x := by dsimp [a]; linarith
  let ν := μ.restrict (Ioi (0:ℝ))
  let F (y t : ℝ) := Real.exp (-y*t)*G t
  let F' (y t : ℝ) := -(t*(Real.exp (-y*t)*G t))
  let M (t : ℝ) := ‖t*(Real.exp (-a*t)*G t)‖
  have hM : Integrable M ν := (hJ a ha).norm
  have hFm (y : ℝ) : AEStronglyMeasurable (F y) ν := by
    apply Measurable.aestronglyMeasurable
    unfold F
    fun_prop
  have hF'm : AEStronglyMeasurable (F' x) ν := by
    apply Measurable.aestronglyMeasurable
    unfold F'
    fun_prop
  have hBound : ∀ᵐ t ∂ν, ∀ y∈Ioi a, ‖F' y t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=μ)] with t ht y hy
    dsimp only [F',M]
    simp only [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg (G t))
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mem_Ioi.mp ht).le (sub_nonneg.mpr (mem_Ioi.mp hy).le)])
  have hDeriv : ∀ᵐ t ∂ν, ∀ y∈Ioi a, HasDerivAt (F · t) (F' y t) y := by
    filter_upwards [] with t y hy
    have hh : HasDerivAt (fun z : ℝ => -z*t) (-t) y := by
      simpa using (hasDerivAt_id y).neg.mul_const t
    have H := hh.exp.mul_const (G t)
    have he : F' y t=Real.exp (-y*t)*(-t)*G t := by
      dsimp only [F']; ring
    rw [he]
    exact H
  have Z := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=F) (bound:=M)
    (Ioi_mem_nhds hax) (Eventually.of_forall hFm) (hI x hx) hF'm hBound hM hDeriv).2
  simpa only [ν,F,F',integral_neg] using Z
