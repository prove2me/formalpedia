-- Prove2me | solution 2 for QuantumImmunology.T28_classical_mimicry_zero_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:58:49.504927+00:00
-- url     : https://prove2.me/submissions/c33cc3ce-aae1-4329-b788-8b22439d8613

theorem solution (x S : Int) :
    (x = 0 → x * (S - x) = 0) ∧ (x = S → x * (S - x) = 0) := by
  refine ⟨fun h => by rw [h, Int.zero_mul], fun h => ?_⟩
  rw [h]
  have h0 : S - S = 0 := by omega
  rw [h0, Int.mul_zero]
