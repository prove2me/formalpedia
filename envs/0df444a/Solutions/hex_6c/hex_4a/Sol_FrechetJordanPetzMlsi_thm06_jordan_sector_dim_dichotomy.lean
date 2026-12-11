-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm06_jordan_sector_dim_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:37:31.430963+00:00
-- url     : https://prove2.me/submissions/b70c67a7-8492-4c0b-9e4a-722cd0267fda

theorem solution (N : Int) (hN : N >= 2) :
    (N - 1) * (N - 1) - 1 = N * (N - 2) /\
    ((N * (N - 2) = 0) <-> N = 2) := by
  refine ⟨by grind, ?_⟩
  constructor
  · intro h
    by_cases h2 : N = 2
    · exact h2
    · have hge : N >= 3 := by omega
      have hm : N * (N - 2) >= 3 * 1 := Int.mul_le_mul hge (by omega) (by omega) (by omega)
      omega
  · intro h; subst h; decide
