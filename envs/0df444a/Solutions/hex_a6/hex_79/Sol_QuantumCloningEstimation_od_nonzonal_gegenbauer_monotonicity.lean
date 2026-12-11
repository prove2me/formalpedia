-- Prove2me | solution 1 for QuantumCloningEstimation.od_nonzonal_gegenbauer_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:18:50.355394+00:00
-- url     : https://prove2.me/submissions/f94a2f6b-6958-48ef-b154-b9513ece736d

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d L m : Int)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hLm : m ≤ L) :
    0 < (L - m + 1) * (L + m + d - 2) ∧
    (L + 1) * (L + d - 2) - (L - m + 1) * (L + m + d - 2) = m * (m + d - 3) ∧
    (L - m + 1) * (L + m + d - 2) ≤ (L + 1) * (L + d - 2) ∧
    (3 ≤ d → (L - m + 1) * (L + m + d - 2) < (L + 1) * (L + d - 2)) := by
  have hnum_pos : 0 < (L - m + 1) * (L + m + d - 2) :=
    mul_pos_int (by omega) (by omega)
  have hdiff : (L + 1) * (L + d - 2) - (L - m + 1) * (L + m + d - 2)
      = m * (m + d - 3) := by grind
  have hnonneg : 0 ≤ m * (m + d - 3) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨hnum_pos, hdiff, by omega, ?_⟩
  intro hd3
  have hstrict : 0 < m * (m + d - 3) := mul_pos_int (by omega) (by omega)
  omega
