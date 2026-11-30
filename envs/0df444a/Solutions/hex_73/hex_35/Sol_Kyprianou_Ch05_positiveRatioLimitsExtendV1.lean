-- Prove2me | solution 1 for Kyprianou.Ch05.positiveRatioLimitsExtendV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:27:09.377269+00:00
-- url     : https://prove2.me/submissions/6e4669f9-1f6f-48c2-a0b5-e4ae2dab51df

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false
/-- Positive scale ratio limits at scales at least one extend to every positive scale. -/
theorem solution (Phi : Real → Real) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ x, 0 < x → 0 < Phi x)
    (hscale : ∀ a, 0 < a → Tendsto (fun x => a*x) l l)
    (h : ∀ a, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r)) :
    ∀ a, 0 < a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r) := by
  intro a ha
  by_cases hA : 1 ≤ a
  · exact h a hA
  · have hAi : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 (lt_of_not_ge hA).le
    obtain ⟨r,hr,hlim⟩ := h a⁻¹ hAi
    refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
    have hh := (hlim.comp (hscale a ha)).inv₀ hr.ne'
    apply hh.congr'
    filter_upwards [hp] with x hx
    change (Phi (a⁻¹*(a*x))/Phi (a*x))⁻¹ = Phi (a*x)/Phi x
    rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,inv_div]
