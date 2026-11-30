-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityNormalisedSecants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:15.795132+00:00
-- url     : https://prove2.me/submissions/a5b3498c-618f-4602-a9b4-033fb3d593f9

import Mathlib
import Theorems.hex_5b.hex_bb.Thm_Kyprianou_Ch05_regularVariationCumulativeScaled
open Filter
open Kyprianou.Ch05
set_option autoImplicit false

/-- Subtract scaled cumulative limits and divide by a fixed interval width. -/
theorem solution (F L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hr : 0 < rho)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (hCum : Tendsto (fun x => F x / (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1)) :
    (∀ a : Real, 0 < a → a < 1 → Tendsto
      (fun x => (F x/(x^rho*L x/Real.Gamma (1+rho)) -
        F (a*x)/(x^rho*L x/Real.Gamma (1+rho)))/(1-a)) l
      (nhds ((1-a^rho)/(1-a)))) ∧
    (∀ b : Real, 1 < b → Tendsto
      (fun x => (F (b*x)/(x^rho*L x/Real.Gamma (1+rho)) -
        F x/(x^rho*L x/Real.Gamma (1+rho)))/(b-1)) l
      (nhds ((b^rho-1)/(b-1)))) := by
  have hs (a : Real) (ha : 0 < a) :=
    regularVariationCumulativeScaled F L rho l he hL hCum hr a ha
      (hScale a ha) (hSlow a ha)
  constructor
  · intro a ha ha1
    exact (hCum.sub (hs a ha)).div_const (1-a)
  · intro b hb
    exact ((hs b (by linarith)).sub hCum).div_const (b-1)
