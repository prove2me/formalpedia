-- Prove2me | solution 1 for StabilizerChromaticChasm.minority_flat_nonorth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:48:59.653037+00:00
-- url     : https://prove2.me/submissions/fde63100-02dc-47c3-8926-263d26c59d1f

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution (q ov : Nat) (hov : 1 ≤ ov) (hle : ov ≤ q) :
    q + q - 2 * ov < 2 * q := by
  omega
