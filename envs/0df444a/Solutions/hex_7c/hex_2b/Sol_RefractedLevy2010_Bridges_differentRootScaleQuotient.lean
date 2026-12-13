-- Prove2me | solution 1 for RefractedLevy2010.Bridges.differentRootScaleQuotient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:46.121836+00:00
-- url     : https://prove2.me/submissions/aed2d92a-35bb-4729-a1ce-dce49026da3d

import Mathlib

open Filter
open scoped Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (p r C D : ℝ) (hpr : p < r) (hD : 0 < D)
    (hW : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 C))
    (hV : Tendsto (fun x : ℝ => Real.exp (-r*x)*V x) atTop (𝓝 D)) :
    Tendsto (fun x : ℝ => W x/V x) atTop (𝓝 0) := by
  have hR : Tendsto (fun x : ℝ => Real.exp ((p-r)*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hpr)).2
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have h := hR.mul (hW.div hV hD.ne')
  simp only [zero_mul] at h
  refine h.congr (fun x => ?_)
  by_cases hx : V x = 0
  · simp [hx]
  · simp only [Pi.div_apply]
    rw [← mul_div_assoc,← mul_assoc,← Real.exp_add]
    have he : (p-r)*x + -p*x = -r*x := by ring
    rw [he,mul_div_mul_left _ _ (Real.exp_pos _).ne']
