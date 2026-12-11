-- Prove2me | solution 2 for FunctionalBatchCodes.T02_universal_batch_length_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:14:42.811049+00:00
-- url     : https://prove2.me/submissions/6e022c06-84ef-4011-829f-cc81888152f9

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (n nL N t : Nat)
    (havg : nL * N ≤ n) (hline : 2 * t ≤ n + nL) :
    2 * t * N ≤ n * (N + 1) := by
  have h1 : 2 * t * N ≤ (n + nL) * N := Nat.mul_le_mul_right N hline
  rw [Nat.add_mul] at h1
  rw [Nat.mul_add, Nat.mul_one]
  omega
