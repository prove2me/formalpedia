-- Prove2me | solution 1 for BesselRatioRiccatiV3.barrier_extremal_optimality_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:31:23.208215+00:00
-- url     : https://prove2.me/submissions/545181df-66e8-4a21-8cde-d3e5856dbd0c

theorem solution
    (n q aN bN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) (hb : 0 < bN) :
    ((0 ≤ 2 * (2 * n) + 2 * q - 2 * aN) ↔ (aN ≤ 2 * n + q)) ∧
    ((0 ≤ (2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) - bN * bN) ↔
      (bN * bN ≤ (2 * n + q) * (2 * n + 3 * q))) ∧
    ((2 * n + 2 * q) * (2 * n + 2 * q) - (2 * n + q) * (2 * n + 3 * q) = q * q) ∧
    ((4 * n + 4 * q - ((2 * n + q) + bN) ≤ 0) ↔ (2 * n + 3 * q ≤ bN)) ∧
    ((2 * n + 3 * q ≤ bN) -> (bN < sN) ->
      ((2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) - bN * bN) * sN +
      2 * (bN * bN) * q < 0) := by
  refine ⟨by omega, ?_, by grind, by omega, ?_⟩
  · have hsimp : (2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) =
        (2 * n + q) * (2 * n + 3 * q) := by grind
    rw [hsimp]; omega
  · intro hge hsb
    have hsimp : (2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) =
        (2 * n + q) * (2 * n + 3 * q) := by grind
    rw [hsimp]
    have h1 : (2 * n + q) * (2 * n + 3 * q) ≤ (2 * n + q) * bN := by
      have : 0 ≤ (2 * n + q) * (bN - (2 * n + 3 * q)) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h2 : (2 * n + q) * bN - bN * bN ≤ -(2 * q * bN) := by
      have : 0 ≤ bN * (bN - (2 * n + 3 * q)) := Int.mul_nonneg (by omega) (by omega)
      grind
    have h3 : (2 * n + q) * (2 * n + 3 * q) - bN * bN ≤ -(2 * q * bN) := by omega
    have h4 : ((2 * n + q) * (2 * n + 3 * q) - bN * bN) * sN ≤ -(2 * q * bN) * sN := by
      have : 0 ≤ (-(2 * q * bN) - ((2 * n + q) * (2 * n + 3 * q) - bN * bN)) * sN :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    have h5 : 0 < 2 * q * bN * (sN - bN) :=
      Int.mul_pos (Int.mul_pos (by omega) hb) (by omega)
    grind
