-- Prove2me | solution 1 for QuantumMorphogenesis.T18_max_growth_below_reactivity_abscissa
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:22:09.241101+00:00
-- url     : https://prove2.me/submissions/5cfd878c-d3e4-442c-b94a-e18789d94530

theorem solution (S B : Int) (hS : 0 ≤ S) (hB : S < B) :
    S * S < B * B := by
  have h1 : S * S ≤ B * S := Int.mul_le_mul_of_nonneg_right (by omega) hS
  have h2 : B * S < B * B := Int.mul_lt_mul_of_pos_left hB (by omega)
  omega
