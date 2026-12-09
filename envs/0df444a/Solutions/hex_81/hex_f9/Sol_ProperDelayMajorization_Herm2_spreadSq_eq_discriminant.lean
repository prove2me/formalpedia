-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.spreadSq_eq_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:18:40.379434+00:00
-- url     : https://prove2.me/submissions/c1ab257c-b3ad-468c-a2ea-bbf6cb268ba0

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (Q : Herm2) :
    Q.spreadSq = Q.trace * Q.trace - 4 * Q.det := by
  unfold spreadSq trace det
  have h1 : (Q.a - Q.c) * (Q.a - Q.c) = Q.a * Q.a - 2 * (Q.a * Q.c) + Q.c * Q.c := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : Q.c * Q.a = Q.a * Q.c := Int.mul_comm Q.c Q.a
    omega
  have h2 : (Q.a + Q.c) * (Q.a + Q.c) = Q.a * Q.a + 2 * (Q.a * Q.c) + Q.c * Q.c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : Q.c * Q.a = Q.a * Q.c := Int.mul_comm Q.c Q.a
    omega
  omega
