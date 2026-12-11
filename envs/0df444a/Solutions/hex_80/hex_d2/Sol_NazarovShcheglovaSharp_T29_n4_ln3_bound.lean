-- Prove2me | solution 1 for NazarovShcheglovaSharp.T29_n4_ln3_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:25:00.094604+00:00
-- url     : https://prove2.me/submissions/84d6865b-bb8b-4ceb-98d6-257d4d9a0ee0

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution :
    1680 + 140 + 21 + 5 = 1846 ∧ 1846 = 2 * 923 ∧ 923 * 10 < 11 * 840 :=
  ⟨rfl, rfl, by omega⟩
