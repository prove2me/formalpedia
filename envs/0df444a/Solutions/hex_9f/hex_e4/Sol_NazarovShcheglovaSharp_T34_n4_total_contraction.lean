-- Prove2me | solution 1 for NazarovShcheglovaSharp.T34_n4_total_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:26:24.009457+00:00
-- url     : https://prove2.me/submissions/8f3e73d8-5e07-4e7c-ba9c-f3ab1346e68b

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution :
    729 * 405 + 11473 * 16 = 478813 ∧ 1280 * 405 = 518400 ∧ 32400 * 16 = 518400 ∧
    478813 < 518400 := ⟨rfl, rfl, rfl, by omega⟩
