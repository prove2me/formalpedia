-- Prove2me | solution 1 for Sublemma.MO.mo_46039
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:43.498552+00:00
-- url     : https://prove2.me/submissions/2ca8cd49-2b44-49d6-8f70-f8bb8aac43a3

import Mathlib
import Definitions.hex_54.hex_37.Def_Sublemma_Rem_mo_46039

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    (1728 * (4 * (-1 : ZMod 5) ^ 3) * (4 * (-1 : ZMod 5) ^ 3 + 27 * 0 ^ 2)⁻¹ = -2) ∧
    (∀ p : ZMod 5 × ZMod 5, onE p → onE (iMap p) ∧ iMap (iMap p) = (p.1, -p.2)) ∧
    ((Finset.univ.filter (fun p : ZMod 5 × ZMod 5 => p.2 ^ 2 = p.1 ^ 3 - p.1)).card = 7) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have : ∀ p : ZMod 5 × ZMod 5, p.2 ^ 2 = p.1 ^ 3 - p.1 →
      ((2 * p.2) ^ 2 = (-p.1) ^ 3 - (-p.1) ∧ (-(-p.1), 2 * (2 * p.2)) = (p.1, -p.2)) := by
    decide +kernel
  intro p hp
  exact this p hp
