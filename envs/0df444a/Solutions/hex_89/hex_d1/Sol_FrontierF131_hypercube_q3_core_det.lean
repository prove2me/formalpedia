-- Prove2me | solution 1 for FrontierF131.hypercube_q3_core_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:47:14.934978+00:00
-- url     : https://prove2.me/submissions/ed648e89-1db5-47fb-a14e-5f59dc670d34

theorem solution :
    let det4 :=
      (-1 : Int) * ((-1) * (2 * 2) - 0)
      + 1 * (1 * ((-2) * (-2)))
      - 1 * ((-1) * ((-2) * (-2)))
    det4 = 12 ∧ (1 * 1 * 2 * 6 = 12) := by
  decide
