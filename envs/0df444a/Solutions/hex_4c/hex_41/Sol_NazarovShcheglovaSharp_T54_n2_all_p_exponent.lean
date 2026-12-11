-- Prove2me | solution 1 for NazarovShcheglovaSharp.T54_n2_all_p_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:31:30.099229+00:00
-- url     : https://prove2.me/submissions/9ea613e8-82c2-4898-8d75-7353f7c56438

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (p : Nat) (hp : 1 ≤ p) :
    (2 * p - 1) + 1 = 2 * p := by omega
