-- Prove2me | solution 1 for Airr_9X9R25.hyp_strong_even_d_units
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:34:36.906631+00:00
-- url     : https://prove2.me/submissions/7628bb67-0873-4429-a131-6dcedbb68a29

theorem solution (k j : Int) :
    (1 + 2 * k - 2 * j = 1 ↔ j = k) ∧ (1 + 2 * k - 2 * j = -1 ↔ j = k + 1) := by
  omega
