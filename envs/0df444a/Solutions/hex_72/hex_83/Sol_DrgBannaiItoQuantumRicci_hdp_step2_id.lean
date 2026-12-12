-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.hdp_step2_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:57:25.855652+00:00
-- url     : https://prove2.me/submissions/8ca3601f-3089-4604-8da0-61342c374544

import Mathlib

theorem solution (q X : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      - (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X))
      = (((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * q * ((q + 1) * (q + 1) * (q + 1))) * (q * (X * X)) := by
  intros
  first
  | ring1
  | (refine ⟨?_, ?_⟩ <;> norm_num <;> nlinarith)
  | (simp only []; norm_num; ring_nf; omega)
  | nlinarith [sq_nonneg ‹Int›]
  | positivity
  | (norm_num <;> decide)
