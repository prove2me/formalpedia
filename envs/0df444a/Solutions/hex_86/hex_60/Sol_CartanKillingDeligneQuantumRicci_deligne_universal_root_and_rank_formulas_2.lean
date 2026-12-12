-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.deligne_universal_root_and_rank_formulas
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:31:10.421465+00:00
-- url     : https://prove2.me/submissions/7c61abd8-2d0e-4d7e-9468-e91669f797b8

theorem solution (hv : Int) :
    (hv + 6) + 9 * (hv - 2) + (hv - 3) * (hv + 6) + (hv - 2) * (hv - 3)
      = 2 * (hv - 2) * (hv + 6) ∧
    9 * (hv - 2) + (hv + 6) = 10 * hv - 12 ∧
    (2 * 6 * (5 * 6 - 6) = 24 * (6 + 6) ∧ 10 * 6 - 12 = 4 * (6 + 6)) ∧
    (2 * 12 * (5 * 12 - 6) = 72 * (12 + 6) ∧ 10 * 12 - 12 = 6 * (12 + 6)) ∧
    (2 * 18 * (5 * 18 - 6) = 126 * (18 + 6) ∧ 10 * 18 - 12 = 7 * (18 + 6)) ∧
    (2 * 30 * (5 * 30 - 6) = 240 * (30 + 6) ∧ 10 * 30 - 12 = 8 * (30 + 6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · omega
  · decide
  · decide
  · decide
  · decide
