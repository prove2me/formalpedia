-- Prove2me | solution 1 for CommutatorEuler.sym_generator_bidiagonal_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:14:35.613138+00:00
-- url     : https://prove2.me/submissions/26dfcd12-5426-4b77-b420-1e2d8f85ed17

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j r : Nat) (hr : r < 2 * j) (hd : 2 * j ≤ d) :
    fact (d - r) * fact (d - 2 * j + r) * (d - 2 * j + r + 1) =
    fact (d - r - 1) * fact (d - 2 * j + r + 1) * (d - r) := by
  have h1 : d - r = (d - r - 1) + 1 := by omega
  have hf1 : fact (d - r) = (d - r) * fact (d - r - 1) := by
    have hstep : fact ((d - r - 1) + 1) = ((d - r - 1) + 1) * fact (d - r - 1) := rfl
    rw [← h1] at hstep
    exact hstep
  have hf2 : fact (d - 2 * j + r + 1) = (d - 2 * j + r + 1) * fact (d - 2 * j + r) := rfl
  rw [hf1, hf2]
  ac_rfl
