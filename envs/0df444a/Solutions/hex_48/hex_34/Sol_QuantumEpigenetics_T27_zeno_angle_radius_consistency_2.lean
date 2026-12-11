-- Prove2me | solution 2 for QuantumEpigenetics.T27_zeno_angle_radius_consistency
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:05:43.70461+00:00
-- url     : https://prove2.me/submissions/1370c283-92bc-4076-aa95-57d62254430f

theorem solution (s g w : Int) (hquad : s * s - g * s + w * w = 0) :
    g * s = s * s + w * w := by
  omega
