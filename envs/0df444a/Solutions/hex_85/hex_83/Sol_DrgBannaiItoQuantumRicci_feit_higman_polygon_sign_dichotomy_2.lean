-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.feit_higman_polygon_sign_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:08:04.673765+00:00
-- url     : https://prove2.me/submissions/21b2a781-9ab0-4643-a3f9-a66c41f80e18

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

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
  · intro ⟨h1, h2⟩; subst h1; subst h2; omega
  · intro ⟨hs2, ht2⟩
    have hprod : s * (2 * t + 1) ≥ 2 * 5 :=
      mul_ge_mul_of_ge hs2 (by omega : 2 * t + 1 ≥ 5) (by omega) (by omega)
    omega
  · have hst : s * t ≥ 1 := mul_ge_mul_of_ge hs ht (by omega) (by omega)
    have hpos : (s - 1) * ((s + 1) * (s * t + 1)) ≥ 0 :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    omega
