-- Prove2me | solution 2 for BesselRatioRiccatiV3.half_integer_noninteger_riccati_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:33:03.820537+00:00
-- url     : https://prove2.me/submissions/4be9728f-e4b8-4224-b178-9a47d21a9a36

theorem solution
    (S C x : Int) (hpyth : C * C - S * S = 1) :
    (1 = C * C - S * S) ∧
    (S * S - x * x =
      S * S * x * x - 2 * S * (C * x - S) - (C * x - S) * (C * x - S)) := by
  exact ⟨hpyth.symm, by grind⟩
