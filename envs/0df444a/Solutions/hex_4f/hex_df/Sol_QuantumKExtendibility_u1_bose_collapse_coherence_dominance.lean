-- Prove2me | solution 1 for QuantumKExtendibility.u1_bose_collapse_coherence_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:32:24.36991+00:00
-- url     : https://prove2.me/submissions/20aaa8b1-ff12-4e48-b7b9-fe49c269d8a4

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution
    (k r q : Nat) (hrq : r ≤ q) (hbound : q + 1 + r ≤ k) :
    (q + 1 - r) * (k - r - q) ≤ (q + 1) * (k - q) := by
  have h1 : q + 1 - r ≤ q + 1 := by omega
  have h2 : k - r - q ≤ k - q := by omega
  exact Nat.mul_le_mul h1 h2
