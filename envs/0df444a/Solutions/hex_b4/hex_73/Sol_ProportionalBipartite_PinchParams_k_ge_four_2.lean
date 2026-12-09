-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.k_ge_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:44:35.952451+00:00
-- url     : https://prove2.me/submissions/998f4d66-be24-4a0d-ad08-855e1db5ed42

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : 4 ≤ P.k := by
  unfold k
  have hp := P.pow2_ge_two
  have hv : 2 ≤ P.u + P.v + 1 := by have := P.huv; omega
  exact Nat.mul_le_mul hp hv
