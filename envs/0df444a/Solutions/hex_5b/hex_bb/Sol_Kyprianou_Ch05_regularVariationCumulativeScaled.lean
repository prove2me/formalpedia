-- Prove2me | solution 1 for Kyprianou.Ch05.regularVariationCumulativeScaled
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:32:45.592293+00:00
-- url     : https://prove2.me/submissions/35bdfe16-7d31-47c4-ad7e-350a3fad20f8

import Mathlib
open Filter
set_option autoImplicit false

/-- Multiply the rescaled asymptotic by its slowly varying ratio. -/
theorem solution
    (F L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hCum : Tendsto (fun x => F x / (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1))
    (hr : 0 < rho) (a : Real) (ha : 0 < a)
    (hScale : Tendsto (fun x => a*x) l l)
    (hSlow : Tendsto (fun x => L (a*x)/L x) l (nhds 1)) :
    Tendsto (fun x => F (a*x)/(x^rho * L x / Real.Gamma (1+rho))) l (nhds (a^rho)) := by
  have h := ((hCum.comp hScale).mul hSlow).mul_const (a^rho)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [he] with x hx
  change F (a*x) / ((a*x)^rho * L (a*x) / Real.Gamma (1+rho)) *
    (L (a*x)/L x) * a^rho = _
  rw [Real.mul_rpow ha.le hx.le]
  have hg : 0 < Real.Gamma (1+rho) := Real.Gamma_pos_of_pos (by linarith)
  field_simp [(hL x hx).ne', (hL (a*x) (mul_pos ha hx)).ne',
    (Real.rpow_pos_of_pos hx rho).ne', (Real.rpow_pos_of_pos ha rho).ne', hg.ne']
