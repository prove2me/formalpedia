-- Prove2me | solution 1 for NazarovShcheglovaSharp.T26_asymptotic_decay_n11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:24:20.668896+00:00
-- url     : https://prove2.me/submissions/86eb617b-3240-463b-94cf-6092f2e34e3f

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (m : Nat) (hm : 10 ≤ m) :
    3 * 94 < 15 * (2 * m - 1) := by omega
