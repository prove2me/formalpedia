-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.hdp_step1_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:28.364648+00:00
-- url     : https://prove2.me/submissions/929e9953-31b6-4b10-96b7-5c5718abb22c

import Mathlib

theorem solution (q X : Int) :
    (2 * ((q * q + 1) * (q * q + q + 1)) - 4) * (q * ((q * q * X - 1) * (q * X - 1)))
      - ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      = ((q * q + 1) * (q * q + q + 1) - 2) * (q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X))) := by
  intros
  first
  | ring1
  | (refine ⟨?_, ?_⟩ <;> norm_num <;> nlinarith)
  | (simp only []; norm_num; ring_nf; omega)
  | nlinarith [sq_nonneg ‹Int›]
  | positivity
  | (norm_num <;> decide)
