-- Prove2me | solution 1 for SystemSqueeze.Accommodation.incremental_profits_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:36:21.737499+00:00
-- url     : https://prove2.me/submissions/6fdedae4-ae0f-49eb-9f91-40eac3d743aa

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_f3.hex_76.Thm_SystemSqueeze_Accommodation_accommodation_equilibrium
import Theorems.hex_96.hex_00.Thm_SystemSqueeze_Accommodation_no_entry_equilibrium

namespace SystemSqueeze.Accommodation

/-- Proof of Proposition 3, p. 36: at the equilibria of the no-entry and accommodation
subgames, `ΔΠ_A^X = γUI(UC − γUI)/(18(1−γ)(1+γ))` and
`ΔΠ_A^Y = γ(UI − γUC)(3UI − 2UC)/(18(1−γ)(1+γ))` (the printed `ΔΠ_A^Y` carries an extra
factor `UI` and the opposite sign; this is the value the stated equilibrium quantities give). -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ)
    (n : NoEntryPrices) (a : AccPrices) (hn : IsNoEntryEq UC n) (ha : IsAccEq UC UI γ a) :
    dPiX UC UI γ n a = γ * UI * (UC - γ * UI) / (18 * (1 - γ) * (1 + γ)) ∧
    dPiY UC UI γ n a = γ * (UI - γ * UC) * (3 * UI - 2 * UC) / (18 * (1 - γ) * (1 + γ)) := by
  classical
  have h1 : 1 + γ ≠ 0 := by linarith [h.2.2.1]
  have h2 : 1 - γ ≠ 0 := by linarith [h.2.2.2.1]
  obtain ⟨hx,hy,ht⟩ := (SystemSqueeze.Accommodation.accommodation_equilibrium UC UI γ h a).1.mp ha
  obtain ⟨hxa,hxb⟩ :=
    (SystemSqueeze.Accommodation.no_entry_equilibrium UC h.1 n).1.mp hn
  constructor
  · simp only [dPiX,qC1,hx,hy,ht,hxa]
    field_simp [h1,h2] <;> ring
  · simp only [dPiY,qC0,qC1,hx,hy,ht,hxa,hxb]
    field_simp [h1,h2] <;> ring


end SystemSqueeze.Accommodation
