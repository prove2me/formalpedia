-- Prove2me | solution 1 for SystemSqueeze.Accommodation.accommodation_profit_split
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:38:02.52931+00:00
-- url     : https://prove2.me/submissions/85008497-d3c4-49f2-a32c-f754b4898e16

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_f3.hex_76.Thm_SystemSqueeze_Accommodation_accommodation_equilibrium

namespace SystemSqueeze.Accommodation

/-- Proof of Proposition 3, p. 37: at the accommodation equilibrium, `A`'s profit splits into
the component profit `(UC − γUI)(2UC + γUI)/(18(1+γ)(1−γ))` and the integrated-system profit
`UI(3UI − γ(2UC + γUI))/(12(1+γ)(1−γ))` (both gross of `K`). -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ)
    (a : AccPrices) (ha : IsAccEq UC UI γ a) :
    componentProfitA UC UI γ a =
        (UC - γ * UI) * (2 * UC + γ * UI) / (18 * (1 + γ) * (1 - γ)) ∧
      integratedProfitA UC UI γ a =
        UI * (3 * UI - γ * (2 * UC + γ * UI)) / (12 * (1 + γ) * (1 - γ)) := by
  classical
  have h1 : 1 + γ ≠ 0 := by linarith [h.2.2.1]
  have h2 : 1 - γ ≠ 0 := by linarith [h.2.2.2.1]
  obtain ⟨hx,hy,ht⟩ := (SystemSqueeze.Accommodation.accommodation_equilibrium UC UI γ h a).1.mp ha
  constructor
  · simp only [componentProfitA,qC1,hx,hy,ht]
    field_simp [h1,h2] <;> ring
  · simp only [integratedProfitA,qIA1,hx,hy,ht]
    field_simp [h1,h2] <;> ring


end SystemSqueeze.Accommodation
