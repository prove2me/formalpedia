-- Prove2me | solution 1 for SymQStab.Nine.exteriorLow
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:54:04.742211+00:00
-- url     : https://prove2.me/submissions/4afa68d5-e2a7-4d3a-adb5-76c631f39db9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_7b.hex_7b.Thm_SymQStab_Nine_exteriorLowSmallW1
import Theorems.hex_ec.hex_89.Thm_SymQStab_Nine_exteriorLowLargeW1

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      0 < ρ → ρ < 3 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hpos hlt
  rcases le_or_gt (W1 g) (1 / 2) with hsm | hlg
  · exact SymQStab.Nine.exteriorLowSmallW1 N g ρ hbal hbool hmono hndict hsm hpos hlt
  · exact SymQStab.Nine.exteriorLowLargeW1 N g ρ hbal hbool hmono hndict hlg hpos hlt
