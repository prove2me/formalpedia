-- Prove2me | solution 1 for Kyprianou.Ch05.densityNormaliserDiverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:25.357799+00:00
-- url     : https://prove2.me/submissions/bf968e0f-21c8-46b3-b825-afe64cdaf511

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
set_option autoImplicit false

/-- Domination by a positive power implies divergence. -/
theorem solution (u : Real → Real) (c p : Real) (hc : 0 < c) (hp : 0 < p)
    (hLower : ∀ᶠ x : Real in atTop, c*x^p ≤ x*u x) :
    Tendsto (fun x : Real => x*u x) atTop atTop := by
  have hpow : Tendsto (fun x : Real => x^p) atTop atTop := tendsto_rpow_atTop hp
  have hg : Tendsto (fun x : Real => c*x^p) atTop atTop := hpow.const_mul_atTop hc
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 hg) b,hLower] with x hx₁ hx₂
  exact hx₁.trans hx₂
