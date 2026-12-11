-- Prove2me | solution 1 for QuantumEcology.T20_witness_initial_biomasses_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:18:09.695103+00:00
-- url     : https://prove2.me/submissions/910d3cbb-4666-4433-a939-21e01df29584

theorem solution :
    2303 > 0 ∧ 1823 > 0 ∧ 1343 > 0 ∧ 863 > 0 ∧
    2303 + 1823 + 1343 + 863 = 4 * 1583 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
