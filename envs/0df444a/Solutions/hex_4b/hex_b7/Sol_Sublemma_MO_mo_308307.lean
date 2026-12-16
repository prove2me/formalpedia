-- Prove2me | solution 1 for Sublemma.MO.mo_308307
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:26.521412+00:00
-- url     : https://prove2.me/submissions/232ac4dd-79ca-4bf6-afd0-4cc9b62cfb0f

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Definitions.hex_08.hex_d0.Def_Sublemma_Defs_mo_308307

set_option autoImplicit false

open Sublemma.Defs.mo_308307
open Problem

theorem solution : ¬ ∀ k : ℕ, 3 ≤ k → ∃ v : ZMod k → ℤ × ℤ, IsSmoothUnitEdgePolygon v := fun h => by
  obtain ⟨v, -, -, -, hd⟩ := h 5 (by omega)
  let D i j := det2 (edge v i) (edge v j)
  obtain ⟨_, _⟩ | ⟨_, _⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' (show D 0 2 * (D 0 2 + 1) = 1 by
    linear_combination (norm := skip) (1 + D 0 2) * ((D 2 3 - D 0 2 - 1) * hd 0 + hd 2 +
      (D 4 0 - D 0 1) * hd 1 + hd 4) - D 0 2 * ((D 3 4 - D 4 0 - D 4 1) * hd 0 + hd 3 + D 4 0 * hd 1)
    simp only [D, edge, det2, show (0 : ZMod 5) + 1 = 1 from rfl, show (1 : ZMod 5) + 1 = 2 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (3 : ZMod 5) + 1 = 4 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, Prod.fst_sub, Prod.snd_sub]
    ring1) <;> omega
