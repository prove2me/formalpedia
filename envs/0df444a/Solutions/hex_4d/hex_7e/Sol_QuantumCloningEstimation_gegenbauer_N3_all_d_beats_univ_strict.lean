-- Prove2me | solution 1 for QuantumCloningEstimation.gegenbauer_N3_all_d_beats_univ_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:17:36.748958+00:00
-- url     : https://prove2.me/submissions/09eb2c69-319e-4d66-8176-be77c818062a

theorem solution (d : Int) (hd : 2 ≤ d) :
    (10 * (d + 4)) * (10 * (d + 4)) - 4 * (d + 4) * (d + 6) * 15 = 40 * (d + 1) * (d + 4) ∧
    10 * (d + 1) * (d + 3) * (d + 3) > (d + 4) * (9 - d) * (9 - d) := by
  refine ⟨by grind, ?_⟩
  have hdiff : 10 * (d + 1) * (d + 3) * (d + 3) - (d + 4) * (9 - d) * (9 - d)
      = 9 * (d * d * d) + 84 * (d * d) + 141 * d - 234 := by grind
  have hd2 : 4 ≤ d * d := by
    have : 0 ≤ (d - 2) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
    have : d * d - 4 = (d - 2) * (d + 2) := by grind
    omega
  have hd3 : 8 ≤ d * d * d := by
    have : 0 ≤ (d - 2) * (d * d + 2 * d + 4) := by
      have : 0 ≤ d * d + 2 * d + 4 := by omega
      exact Int.mul_nonneg (by omega) this
    have : d * d * d - 8 = (d - 2) * (d * d + 2 * d + 4) := by grind
    omega
  omega
