-- Prove2me | solution 1 for NazarovShcheglovaSharp.T55_n2_superadditivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:31:46.898553+00:00
-- url     : https://prove2.me/submissions/149f099c-3620-485d-8371-f81559544814

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (p : Nat) (hp : 1 ≤ p) :
    p ≤ 2 * p - 1 := by omega
