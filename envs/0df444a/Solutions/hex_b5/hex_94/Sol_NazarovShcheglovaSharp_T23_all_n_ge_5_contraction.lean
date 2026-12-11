-- Prove2me | solution 1 for NazarovShcheglovaSharp.T23_all_n_ge_5_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:23:36.314095+00:00
-- url     : https://prove2.me/submissions/b57c0f4a-4d62-47d0-b001-5c375154bf64

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (m : Nat) (hm : 4 ≤ m) :
    94 < 15 * (2 * m - 1) := by omega
