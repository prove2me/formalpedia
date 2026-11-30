-- Prove2me | solution 1 for N4Code.lin_y_rel_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:30.57323+00:00
-- url     : https://prove2.me/submissions/ce108af4-fbbf-434b-b4c4-cdedd204309a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
import Theorems.hex_a2.hex_93.Thm_N4Code_lin_dCode_replace_flip
import Theorems.hex_f0.hex_f2.Thm_N4Code_replace_3_5_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY4 C t y) :
    dCode C y = linO C y ∧ dCode C y = dCode C' (flipBit t y) ∧
      dCode C' (flipBit t y) = linP C y := by
  have hrep : C' = replaceColumn C t col5 := replace_3_5_eq C C' t hcol' hsame
  have hdC : dCode C y = min (linO C y) (linP C y) := lin_dCode_eq_min C y
  have hdC'f : dCode C' (flipBit t y) = min (linOp C t y) (linP C y) := by
    rw [hrep, lin_dCode_replace_flip C t y hcol]
  rcases hy with ⟨h1, h2, h3⟩
  have hdO : dCode C y = linO C y := by
    rw [hdC]
    rw [h1, h2]
    simp
  have hdP' : dCode C' (flipBit t y) = linP C y := by
    rw [hdC'f]
    have hle : linP C y ≤ linOp C t y := by
      have hd : linP C y = linO C y := h1.trans h2
      rw [hd]
      exact le_of_lt h3
    rw [min_eq_right hle]
  constructor
  · exact hdO
  · constructor
    · rw [hdO, hdP']
      exact (h1.trans h2).symm
    · exact hdP'
end N4Code
