-- Prove2me | solution 2 for QuantumAllostery.T15_allK_ceiling_strictly_below_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:16:36.545396+00:00
-- url     : https://prove2.me/submissions/7fcf1e0e-40f8-4b56-b7c5-8c5ce22afcc0

theorem solution (s : Int) (_hs : 0 < s) :
    2 * s < 2 * (s + 1) ∧ (2 * 2 : Int) * 3 = 4 * (2 + 1) :=
  ⟨by omega, by omega⟩
