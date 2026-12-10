-- Prove2me | solution 1 for QuantumImmunology.T10_commutator_exact_conservation_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:25:59.535023+00:00
-- url     : https://prove2.me/submissions/a2743bda-26aa-4d13-94d1-639411d3fd3c

theorem solution (alpha dot Lc : Int) :
    (alpha - alpha) * (dot * Lc) = 0 := by
  have : alpha - alpha = 0 := by omega
  rw [this, Int.zero_mul]
