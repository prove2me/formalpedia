-- Prove2me | solution 1 for N4Code.wordFlip01_flipBit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:56.904799+00:00
-- url     : https://prove2.me/submissions/55273999-9104-492c-9296-71e8e1a330e5

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    wordFlip01 C (flipBit t y) = flipBit t (wordFlip01 C y) := by
  funext u
  unfold wordFlip01 wordTransform flipBit
  by_cases hut : u = t
  · subst u
    have hf : swapFlip01 C t = false := by
      unfold swapFlip01
      rw [hcol]; decide
    simp [hf]
  · by_cases hf : swapFlip01 C u = true <;> simp [hf, hut]
end N4Code
