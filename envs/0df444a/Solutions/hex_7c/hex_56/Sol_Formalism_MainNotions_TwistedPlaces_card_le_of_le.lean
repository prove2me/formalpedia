-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.card_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:20.584138+00:00
-- url     : https://prove2.me/submissions/7c6ec966-6186-4c78-90d3-9c968f8773aa

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y) (hT : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ Y) :
    (T.card : ℝ) ≤ Y := by
  have hsub : T ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro l hl
    obtain ⟨h1, h2⟩ := hT l hl
    exact Finset.mem_Icc.2 ⟨h1, Nat.le_floor h2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  calc (T.card : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hc
    _ ≤ Y := Nat.floor_le hY
end Formalism.MainNotions.TwistedPlaces
