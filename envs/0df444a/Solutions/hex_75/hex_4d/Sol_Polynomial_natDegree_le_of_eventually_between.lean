-- Prove2me | solution 1 for Polynomial.natDegree_le_of_eventually_between
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:39.603359+00:00
-- url     : https://prove2.me/submissions/dfefbd30-e73b-4bd9-b7d2-8ee8befe0964

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Theorems.hex_2a.hex_84.Thm_Polynomial_coeff_le_coeff_of_eventually_le

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {p q₁ q₂ : ℚ[X]} {n : ℕ} (h₁ : q₁.natDegree ≤ n)
    (h₂ : q₂.natDegree ≤ n)
    (h : ∀ᶠ t : ℕ in atTop, q₁.eval (t : ℚ) ≤ p.eval (t : ℚ) ∧ p.eval (t : ℚ) ≤ q₂.eval (t : ℚ)) :
    p.natDegree ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  set m := p.natDegree with hm
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hm] at hlt
  have hq₁ : q₁.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (h₁.trans_lt hlt)
  have hq₂ : q₂.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hlt)
  have hlow := coeff_le_coeff_of_eventually_le (h₁.trans hlt.le) le_rfl (h.mono fun _ ht ↦ ht.1)
  have hupp := coeff_le_coeff_of_eventually_le le_rfl (h₂.trans hlt.le) (h.mono fun _ ht ↦ ht.2)
  have : p.coeff m = 0 := le_antisymm (hq₂ ▸ hupp) (hq₁ ▸ hlow)
  exact leadingCoeff_ne_zero.mpr hp0 this
end Polynomial
