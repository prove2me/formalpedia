-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.cospectral_t8_vs_chang_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:58:19.612522+00:00
-- url     : https://prove2.me/submissions/e84ed6f9-5e21-4058-a09a-fb804c72415e

theorem solution (x : Int) :
    (4 * (x * x - 6 * x) + 88 = 4 * (x * x - 2 * x - 4) + (104 - 16 * x)) ∧
    (4 * (x * x - 6 * x) + 88 = 4 * (x * x - 2 * x - 2) + (96 - 16 * x)) ∧
    (4 * ((3 : Int) * 3 - 6 * 3) + 88 = 52 ∧ 4 * ((4 : Int) * 4 - 6 * 4) + 88 = 56) ∧
    ((5 : Int) * 16 < 9 * 9) ∧
    ((3 : Int) * 16 < 7 * 7) ∧
    ((3 : Int) * 3 < 3 * 4) ∧
    ((43 : Int) < 13 * 7) := by
  refine ⟨by grind, by grind, ?_⟩
  decide
