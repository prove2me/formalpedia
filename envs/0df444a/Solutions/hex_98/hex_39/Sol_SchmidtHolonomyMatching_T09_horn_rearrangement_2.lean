-- Prove2me | solution 1 for SchmidtHolonomyMatching.T09_horn_rearrangement_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:34:22.115671+00:00
-- url     : https://prove2.me/submissions/e74f56fb-d42b-43e6-adfc-572ae73d735f

theorem solution (s1 s2 t1 t2 : Int) (hs : s2 ≤ s1) (ht : t2 ≤ t1) :
    s1 * t2 + s2 * t1 ≤ s1 * t1 + s2 * t2 := by
  have h3 : 0 ≤ (s1 - s2) * (t1 - t2) := Int.mul_nonneg (by omega) (by omega)
  have h4 : (s1 * t1 + s2 * t2) - (s1 * t2 + s2 * t1) = (s1 - s2) * (t1 - t2) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  omega
