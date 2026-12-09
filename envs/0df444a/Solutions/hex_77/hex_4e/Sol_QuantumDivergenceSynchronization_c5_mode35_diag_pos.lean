-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_mode35_diag_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:46:53.073072+00:00
-- url     : https://prove2.me/submissions/dce2c96d-80dd-4c05-9b3c-919fb49a840e

theorem solution (A B D : Int)
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hBD : 0 < B + D) :
    0 < 14 * A + 5 * B ∧ 0 < 14 * D + 5 * B :=
  ⟨by omega, by omega⟩
