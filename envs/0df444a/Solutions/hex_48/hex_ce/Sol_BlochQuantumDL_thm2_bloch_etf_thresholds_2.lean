-- Prove2me | solution 2 for BlochQuantumDL.thm2_bloch_etf_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:03:54.293325+00:00
-- url     : https://prove2.me/submissions/3c9645f6-37d0-4166-b56a-8608abcc87c8

import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG

theorem solution (n : Int) (hn : n ≥ 3) :
    ((n - 2) + 2 = n) ∧
    (0 < (n - 1) * (n - 2)) ∧
    (3 ≤ 1 + 2 ∧ 4 ≤ 2 + 2 ∧ 6 ≤ 4 + 2) ∧
    (4 > 1 + 2 ∧ 5 > 2 + 2 ∧ 7 > 4 + 2) := by
  refine ⟨by omega, Int.mul_pos (by omega) (by omega), by decide, by decide⟩
