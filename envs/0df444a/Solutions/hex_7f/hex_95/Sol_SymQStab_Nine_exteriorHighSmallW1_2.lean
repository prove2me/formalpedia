-- Prove2me | solution 2 for SymQStab.Nine.exteriorHighSmallW1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:15:05.211751+00:00
-- url     : https://prove2.me/submissions/bf0e4cb3-c5d4-4179-aaa4-d5221ec6aa31
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6e.hex_21.Thm_SymQStab_Nine_exteriorHighSmallW1Tail
import Theorems.hex_ad.hex_f5.Thm_SymQStab_Nine_exteriorHighSmallW1Band

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hW hlo hhi
  rcases le_or_gt ρ (9999 / 10000) with hband | htail
  · exact SymQStab.Nine.exteriorHighSmallW1Band N g ρ hbal hbool hmono hndict hW hlo hband
  · exact SymQStab.Nine.exteriorHighSmallW1Tail N g ρ hbal hbool hmono hndict hW (le_of_lt htail) hhi
