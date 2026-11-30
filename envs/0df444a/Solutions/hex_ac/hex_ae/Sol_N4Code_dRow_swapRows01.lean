-- Prove2me | solution 1 for N4Code.dRow_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:22.794987+00:00
-- url     : https://prove2.me/submissions/1f07c963-8fc0-4150-835c-53489dc917d7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_c6.hex_f8.Thm_N4Code_wordTransform_refl_inv_eq
import Theorems.hex_97.hex_4c.Thm_N4Code_dRow_equiv
import Theorems.hex_6a.hex_69.Thm_N4Code_wordTransform_inv_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (_h07 : Columns07 C) (j : Fin 4) (y : Word n) :
    dRow (swapRows01Code C) j (wordFlip01 C y) = dRow C (swap01 j) y := by
  have hdef : ∀ t : Fin n, swapRows01Code C t =
      rowPermute swap01 (if swapFlip01 C t then flipCol (C t) else C t) := by
    intro t
    rfl
  have h := dRow_equiv C (swapRows01Code C) (ρ := swap01) (p := Equiv.refl (Fin n))
    (f := swapFlip01 C) hdef j (wordFlip01 C y)
  have hself : wordTransform (Equiv.refl (Fin n)) (swapFlip01 C) (wordFlip01 C y) = y := by
    unfold wordFlip01
    rw [← wordTransform_refl_inv_eq (swapFlip01 C)]
    exact wordTransform_inv_left (Equiv.refl (Fin n)) (swapFlip01 C) y
  rw [hself] at h
  simpa using h
end N4Code
