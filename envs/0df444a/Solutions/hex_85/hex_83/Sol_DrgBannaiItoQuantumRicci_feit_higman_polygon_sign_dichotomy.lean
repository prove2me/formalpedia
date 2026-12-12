-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.feit_higman_polygon_sign_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:02:17.550329+00:00
-- url     : https://prove2.me/submissions/bb0b1761-74cf-4a2d-9b2f-cf68af0cea04


theorem solution (s t : Int) (hs : s ≥ 1) (ht : t ≥ 1) :
    let k := s * (t + 1)
    let a1 := s - 1
    -- GH / GO exact numerator 4 * (1 - (2k - a1)/4) = 3 - s*(2t + 1)
    (4 - 2 * k + a1 = 3 - s * (2 * t + 1)) ∧
    -- Thin case s = t = 1 gives 0
    (s = 1 ∧ t = 1 → 3 - s * (2 * t + 1) = 0) ∧
    -- Thick case s >= 2, t >= 2 gives <= -7 < 0 (strictly negative!)
    (s ≥ 2 ∧ t ≥ 2 → 3 - s * (2 * t + 1) ≤ -7) ∧
    -- GQ(s, t) always strictly positive: (s-1)*(s+1)*(s*t+1) + 4 >= 4 > 0
    ((s - 1) * ((s + 1) * (s * t + 1)) + 4 ≥ 4) := by
  dsimp only
  refine ⟨by grind, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; decide
  · rintro ⟨h1, h2⟩
    have := Int.mul_le_mul h1 (show 5 ≤ 2 * t + 1 by omega) (by decide) (by omega)
    omega
  · have hst : 0 ≤ s * t := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_nonneg (show 0 ≤ s - 1 by omega) (Int.mul_nonneg (show 0 ≤ s + 1 by omega) (show 0 ≤ s * t + 1 by omega))
    omega
