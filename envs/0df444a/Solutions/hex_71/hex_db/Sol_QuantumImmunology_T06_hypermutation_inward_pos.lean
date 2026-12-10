-- Prove2me | solution 1 for QuantumImmunology.T06_hypermutation_inward_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:25:03.6083+00:00
-- url     : https://prove2.me/submissions/b6f0f0da-aa0b-4431-8c04-4534a24c852f

theorem solution (mu d : Int) (hmu : 0 < mu) (hd : 2 ≤ d) :
    0 < mu * d := by
  exact Int.mul_pos hmu (by omega)
