-- Prove2me | solution 1 for SchmidtHolonomyMatching.T27_alpha_theta_double_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:38:40.046583+00:00
-- url     : https://prove2.me/submissions/b59c5f83-31dc-4a71-b8c5-28e38510f224

theorem solution (m : Int) :
    m * ((1 - 1) * (1 - 1)) * ((m * 1 - 1) * (m * 1 - 1)) = 0 ∧
    (∀ t : Int, m * t = 1 → m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) = 0) := by
  constructor
  · omega
  · intro t hmt
    rw [hmt]
    have h0 : (1 : Int) - 1 = 0 := rfl
    rw [h0, Int.mul_zero, Int.mul_zero]
