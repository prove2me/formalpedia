-- Prove2me | solution 1 for StabilizerChromaticChasm.cayley_averaging_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:48:43.073769+00:00
-- url     : https://prove2.me/submissions/b1a36681-a5c1-4528-a6c6-f30fe7d5bea1

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution (k a M : Nat) (hk : 0 < k)
    (hdouble : k * a ≤ (k - 1) * M) :
    a ≤ ((k - 1) * M) / k := by
  exact (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hdouble)
