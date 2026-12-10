-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.m_pos_from_cost_for_k_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:35:01.045828+00:00
-- url     : https://prove2.me/submissions/2aa4022d-2c5d-456c-a00c-296140f714ae

theorem solution (g rem : Nat) (hg : g ≥ 12) (hrem : rem ≥ 3)
    (hcost : g * (g - 2) * rem ≤ 48 * rem) : False := by
  have h1 : g * (g - 2) ≥ 12 * 10 := Nat.mul_le_mul hg (by omega)
  have h2 : g * (g - 2) * rem ≥ 120 * rem := Nat.mul_le_mul_right rem h1
  omega
