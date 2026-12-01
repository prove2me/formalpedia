-- Prove2me | solution 1 for SystemSqueeze.Accommodation.squeeze_minus_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:39:47.835162+00:00
-- url     : https://prove2.me/submissions/575d3017-424e-4ab3-80d4-4d43dee47f22

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_a3.hex_bc.Thm_SystemSqueeze_Accommodation_incremental_profits_closed_form

namespace SystemSqueeze.Accommodation

/-- Proof of Proposition 3, p. 36: at the equilibria of the no-entry and accommodation
subgames, `ΔΠ_A^X − ΔΠ_A^Y = γ(UC − UI)(UI(3+γ) − 2γUC)/(18(1−γ)(1+γ))`, and on the
admissible range the factor `UI(3+γ) − 2γUC` is strictly positive. -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ)
    (n : NoEntryPrices) (a : AccPrices) (hn : IsNoEntryEq UC n) (ha : IsAccEq UC UI γ a) :
    dPiX UC UI γ n a - dPiY UC UI γ n a =
        γ * (UC - UI) * (UI * (3 + γ) - 2 * γ * UC) / (18 * (1 - γ) * (1 + γ)) ∧
      0 < UI * (3 + γ) - 2 * γ * UC := by
  classical
  have h1 : 1 + γ ≠ 0 := by linarith [h.2.2.1]
  have h2 : 1 - γ ≠ 0 := by linarith [h.2.2.2.1]
  obtain ⟨hx,hy⟩ := SystemSqueeze.Accommodation.incremental_profits_closed_form UC UI γ h n a hn ha
  have hp := h.2.1
  have hg := h.2.2.1
  have hlt := h.2.2.2.1
  constructor
  · rw [hx,hy]
    field_simp [h1,h2] <;> ring
  · by_cases hUI : UC ≤ UI
    · have hhh := mul_le_mul_of_nonneg_left hUI (show 0 ≤ 2*γ by positivity)
      have hh := mul_lt_mul_of_pos_right (show 2*γ < 3+γ by linarith) hp
      linarith only [hhh,hh]
    · have hltU : UI < UC := lt_of_not_ge hUI
      have ha := h.2.2.2.2.2 hltU
      have hm := (le_div_iff₀ hp).mp ha
      have hv : γ*UI+UC ≤ Real.sqrt (UC^2+3*UI^2) := by linarith only [hm]
      have hpow := pow_le_pow_left₀ (add_nonneg (mul_nonneg hg.le hp.le) h.1.le) hv 2
      rw [Real.sq_sqrt (by positivity)] at hpow
      have hm' : 2*γ*UC ≤ ((3-γ^2)*UI*UI)/UI := (le_div_iff₀ hp).mpr (by nlinarith only [hpow])
      have hhh : 2*γ*UC ≤ (3-γ^2)*UI := by rwa [mul_div_cancel_right₀ _ hp.ne'] at hm'
      have hh : (3-γ^2)*UI < (3+γ)*UI :=
        mul_lt_mul_of_pos_right (by nlinarith only [hg,sq_nonneg γ]) hp
      linarith only [hhh,hh]


end SystemSqueeze.Accommodation
