-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.bernoulli_trapezoid_kernels_positive_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:21:33.726359+00:00
-- url     : https://prove2.me/submissions/127bd77d-f5f4-4790-be64-6f10093b58bc

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_02.hex_e9.Thm_QuadraturePeanoGrussEuler_sq_nonneg_int

open QuadraturePeanoGrussEuler

theorem solution (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    let W := p * (q - p);
    -(p ^ 2 - p * q) = W ∧
    p ^ 4 - 2 * p ^ 3 * q + p ^ 2 * q ^ 2 = W ^ 2 ∧
    -(2 * p ^ 6 - 6 * p ^ 5 * q + 5 * p ^ 4 * q ^ 2 - p ^ 2 * q ^ 4) = W ^ 2 * (2 * W + q ^ 2) ∧
    3 * p ^ 8 - 12 * p ^ 7 * q + 14 * p ^ 6 * q ^ 2 - 7 * p ^ 4 * q ^ 4 + 2 * p ^ 2 * q ^ 6
      = W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4) ∧
    0 ≤ W ∧
    0 ≤ W ^ 2 * (2 * W + q ^ 2) ∧
    0 ≤ W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4) := by
  dsimp only
  have hW : 0 ≤ p * (q - p) := Int.mul_nonneg hp0 (by omega)
  have hW2 : 0 ≤ (p * (q - p)) ^ 2 := sq_nonneg_int _
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg_int q
  have hq4 : 0 ≤ q ^ 4 := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg_int _
  have hWq2 : 0 ≤ p * (q - p) * q ^ 2 := Int.mul_nonneg hW hq2
  have h4Wq2 : 0 ≤ 4 * (p * (q - p)) * q ^ 2 := by
    have : 4 * (p * (q - p)) * q ^ 2 = 4 * (p * (q - p) * q ^ 2) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) hWq2
  refine ⟨by grind, by grind, by grind, by grind, hW, ?_, ?_⟩
  · exact Int.mul_nonneg hW2 (by omega)
  · exact Int.mul_nonneg hW2 (by omega)
