-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.a_lt_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:44:19.330008+00:00
-- url     : https://prove2.me/submissions/1ba4a75e-c056-4238-a0e1-95e6f47786f2

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.a < P.k := by
  unfold a k
  have hp := P.pow2_ge_two
  have h1 : 2 * P.u + 1 < P.u + P.v + 1 := by have := P.huv; omega
  exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
