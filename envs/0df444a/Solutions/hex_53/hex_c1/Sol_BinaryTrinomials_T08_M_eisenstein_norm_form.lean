-- Prove2me | solution 1 for BinaryTrinomials.T08_M_eisenstein_norm_form
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:44:58.267097+00:00
-- url     : https://prove2.me/submissions/9eb24c78-d86c-4a54-b78e-5001ba9de9c0

import Mathlib.Tactic.Ring
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (k : Nat) : M_mod k = npow 2 k * npow 2 k + 3 := by
  have : pow4 k = npow 2 k * npow 2 k := by
    induction k with
    | zero => rfl
    | succ n ih => simp only [pow4, npow]; rw [ih]; ring
  simp only [M_mod, this]
