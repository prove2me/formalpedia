-- Prove2me | solution 1 for QuantumCloningEstimation.cloning_tier1_lt_tier2_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:17:03.52653+00:00
-- url     : https://prove2.me/submissions/4605667d-246e-4a1f-8e14-80cf98e5a004

theorem solution (d : Int) (hd : 2 ≤ d) :
    (d + 1) * (d + 1) * (d * d + 4 * d - 4) - (d * d + 3 * d - 2) * (d * d + 3 * d - 2)
      = 8 * (d - 1) ∧
    0 < 8 * (d - 1) := by
  exact ⟨by grind, by omega⟩
