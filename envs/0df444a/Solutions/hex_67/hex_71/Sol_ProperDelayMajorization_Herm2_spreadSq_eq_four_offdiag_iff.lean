-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.spreadSq_eq_four_offdiag_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:19:19.647571+00:00
-- url     : https://prove2.me/submissions/6c41277a-3393-4d7f-a6c3-f58db0ca6d67

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (Q : Herm2) :
    Q.spreadSq = 4 * Q.b.normSq ↔ Q.a = Q.c := by
  unfold spreadSq
  constructor
  · intro h
    have hsq : (Q.a - Q.c) * (Q.a - Q.c) = 0 := by omega
    have hz : Q.a - Q.c = 0 := by
      rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
    omega
  · intro h
    rw [h]
    simp
