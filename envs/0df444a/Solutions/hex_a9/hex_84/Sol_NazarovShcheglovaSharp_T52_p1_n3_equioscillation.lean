-- Prove2me | solution 1 for NazarovShcheglovaSharp.T52_p1_n3_equioscillation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:30:56.11141+00:00
-- url     : https://prove2.me/submissions/0c3e88b1-ede2-4b10-aaa8-2ffad79f7be8

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (c S : Int) (h : c * c + 2 * S * c = S * S) :
    S * S - 2 * S * c = c * c := by omega
