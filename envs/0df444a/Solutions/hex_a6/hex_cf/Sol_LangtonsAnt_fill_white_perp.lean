-- Prove2me | solution 1 for LangtonsAnt.fill_white_perp
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:56.849685+00:00
-- url     : https://prove2.me/submissions/1c1ab053-bee9-44c2-a00c-7a5a56617299

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_9a.hex_ad.Thm_LangtonsAnt_stretchN_black_iff

open LangtonsAnt in
theorem solution {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (a b : Int) (n : Nat) (σ : State)
    (hw₂ : ∀ z, b - 4 ≤ L₂.lev z → L₂.lev z < b → σ.col z = false)
    (hw₁ : ∀ z, a - 4 ≤ L₁.lev z → L₁.lev z < a → σ.col z = false) :
    ∀ y, a - 4 ≤ L₁.lev y → L₁.lev y < a → (stretchN L₂ b n σ).col y = false := by
  intro y h1 h2
  cases hc : (stretchN L₂ b n σ).col y with
  | false => rfl
  | true =>
    obtain ⟨z, hz, e⟩ := (stretchN_black_iff L₂ b n σ hw₂ y).mp hc
    have hl : L₁.lev z = L₁.lev y := by
      rw [← e]
      unfold moveCell
      by_cases hb : L₂.lev z < b
      · rw [if_pos hb]
      · rw [if_neg hb, h.lev₁_nsmul]
    rw [hw₁ z (by omega) (by omega)] at hz
    exact absurd hz (by decide)
