-- Prove2me | solution 1 for QuantumKExtendibility.werner_bose_gap_strictness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:34:22.502335+00:00
-- url     : https://prove2.me/submissions/3ac64889-c203-4a14-968c-fdaa52b3c4b1

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d k : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    1 ≤ min k (d - 1) ∧
    (1 < min k (d - 1) ↔ (3 ≤ d ∧ 2 ≤ k)) := by
  by_cases hle : k ≤ d - 1
  · rw [Nat.min_eq_left hle]; omega
  · rw [Nat.min_eq_right (by omega)]; omega
