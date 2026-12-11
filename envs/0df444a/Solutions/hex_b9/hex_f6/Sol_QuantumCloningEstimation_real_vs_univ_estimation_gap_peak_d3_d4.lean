-- Prove2me | solution 1 for QuantumCloningEstimation.real_vs_univ_estimation_gap_peak_d3_d4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:14:47.79507+00:00
-- url     : https://prove2.me/submissions/39928c8f-89eb-40a9-86e9-08980b642ebe

theorem solution (d : Int) (hd : 2 ≤ d) :
    3 * (d + 1) - 2 * (d + 2) = d - 1 ∧
    (d + 1) * (d + 2) - 10 * (d - 1) = (d - 3) * (d - 4) ∧
    0 ≤ (d - 3) * (d - 4) := by
  refine ⟨by omega, by grind, ?_⟩
  by_cases h3 : d ≤ 3
  · have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> omega
  · exact Int.mul_nonneg (by omega) (by omega)
