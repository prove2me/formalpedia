-- Prove2me | solution 1 for NazarovShcheglovaSharp.T46_exact_const_n3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:29:19.520033+00:00
-- url     : https://prove2.me/submissions/d028b6eb-fa78-471f-9e62-5b78ed80853e

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution : invLam3Sq 3 = 5120 ∧ 32 * 32 * 5 = 5120 := ⟨rfl, rfl⟩
