-- Prove2me | solution 1 for NazarovShcheglovaSharp.T30_n4_alpha1_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:25:17.069306+00:00
-- url     : https://prove2.me/submissions/4baa75f7-8ae7-46d6-8dfd-badcb4cee04c

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution :
    2 * (9 ^ 3) = 1458 ∧ 5 * (8 ^ 3) = 2560 ∧ 1458 = 2 * 729 ∧ 2560 = 2 * 1280 :=
  ⟨rfl, rfl, rfl, rfl⟩
