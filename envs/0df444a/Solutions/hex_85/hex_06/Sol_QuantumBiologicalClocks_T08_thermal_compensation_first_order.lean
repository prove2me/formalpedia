-- Prove2me | solution 1 for QuantumBiologicalClocks.T08_thermal_compensation_first_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:14:11.014147+00:00
-- url     : https://prove2.me/submissions/f0f09ed0-5117-43de-964c-05e54b3c921d

theorem solution (S two_gp dS dtwo_gp : Int)
    (hbal : two_gp = S) :
    -(S - two_gp) * (dS - dtwo_gp) = 0 := by
  rw [hbal]; simp
