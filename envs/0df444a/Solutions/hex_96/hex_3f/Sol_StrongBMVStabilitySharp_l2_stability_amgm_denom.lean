-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_stability_amgm_denom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:48:52.200431+00:00
-- url     : https://prove2.me/submissions/b39d8236-7675-4b28-b00c-80da1516fdce

import Mathlib
import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5
theorem solution (s y p q : Int) (hp : p ≥ 0) (hpq : p ≤ q) :
    (1 + y) * (1 + s * s * y) - (s + 1) * (s + 1) * y = (1 - s * y) * (1 - s * y) ∧
    (1 - s * y) * (1 - s * y) ≥ 0 ∧
    q * q - (p * q + (q - p) * (q - p)) = p * (q - p) ∧
    p * (q - p) ≥ 0 := by
  refine ⟨by ring, by nlinarith [sq_nonneg (1 - s*y)], by ring, by nlinarith⟩
