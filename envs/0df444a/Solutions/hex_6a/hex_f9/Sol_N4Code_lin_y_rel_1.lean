-- Prove2me | solution 1 for N4Code.lin_y_rel_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:01.841887+00:00
-- url     : https://prove2.me/submissions/ae248615-4d5c-4d01-91ef-8fa1c4b894ce

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
import Theorems.hex_97.hex_1a.Thm_N4Code_lin_dCode_replace
import Theorems.hex_f0.hex_f2.Thm_N4Code_replace_3_5_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY1 C t y) :
    dCode C y = dCode C' y ∧ dCode C y = linO C y := by
  have hrep : C' = replaceColumn C t col5 := replace_3_5_eq C C' t hcol' hsame
  have hdC : dCode C y = min (linO C y) (linP C y) := lin_dCode_eq_min C y
  have hdC' : dCode C' y = min (linO C y) (linPp C t y) := by
    rw [hrep, lin_dCode_replace C t y hcol]
  rcases hy with hy | hy
  · rcases hy with ⟨h1, h2⟩
    have hdOp : linO C y ≤ linPp C t y := by
      simpa [linPp] using (le_trans h1 (le_of_lt h2))
    constructor
    · rw [hdC, hdC']
      simp [linPp]
      rw [min_eq_left h1, min_eq_left (le_trans h1 (le_of_lt h2))]
    · rw [hdC, min_eq_left h1]
  · rcases hy with ⟨h1, h2, h3⟩
    have hdP : linO C y ≤ linP C y := le_trans h1 h2
    constructor
    · rw [hdC, hdC']
      simp [linPp]
      rw [min_eq_left hdP, min_eq_left h1]
    · rw [hdC, min_eq_left hdP]
end N4Code
