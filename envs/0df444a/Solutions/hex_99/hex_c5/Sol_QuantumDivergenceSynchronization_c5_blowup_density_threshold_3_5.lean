-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_blowup_density_threshold_3_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:47:09.920052+00:00
-- url     : https://prove2.me/submissions/981a3ed4-4cf8-486b-a96a-558f0bbdf62b

theorem solution (m : Int) (hm : 1 ≤ m) :
    5 * (3 * m - 1) = 3 * (5 * m) - 5 ∧ 0 < 3 * m - 1 :=
  ⟨by omega, by omega⟩
