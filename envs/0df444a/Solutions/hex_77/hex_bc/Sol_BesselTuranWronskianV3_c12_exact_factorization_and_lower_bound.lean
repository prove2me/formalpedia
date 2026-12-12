-- Prove2me | solution 1 for BesselTuranWronskianV3.c12_exact_factorization_and_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:17:55.558962+00:00
-- url     : https://prove2.me/submissions/52dce6fc-839d-44e8-8763-2181ef978621

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (r1 r2 q p : Int)
    (hq : 0 < q) (hp : 0 ≤ p) (hle : 2 * p ≤ q) :
    (r1 * r1 * (1 + 3 * r2 * r2) * 1 - (2 * r1 * r1) * (2 * r1 * r1 * r1 * r1) =
      r1 * r1 * (1 + 3 * r2 * r2 - 4 * (r1 * r1 * r1 * r1))) ∧
    (3 * (q * q * q * q) ≤ 4 * (q * q * q * q - 4 * (p * p * p * p))) := by
  refine ⟨by grind, ?_⟩
  have h1 : 2 * p * (2 * p) ≤ q * q := Int.mul_le_mul hle hle (by omega) (by omega)
  have h2 : 0 ≤ (2 * p) * (2 * p) := Int.mul_nonneg (by omega) (by omega)
  have h3 : (2 * p * (2 * p)) * (2 * p * (2 * p)) ≤ (q * q) * (q * q) :=
    Int.mul_le_mul h1 h1 h2 (by omega)
  grind
