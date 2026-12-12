-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.bernoulli_kernel_envelope_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:22:29.299894+00:00
-- url     : https://prove2.me/submissions/17552eb5-9785-4da0-91f7-a2fc3c22045d

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_f1.hex_e8.Thm_QuadraturePeanoGrussEuler_bernoulli_midpoint_kernels_positive_w
import Theorems.hex_9a.hex_d0.Thm_QuadraturePeanoGrussEuler_bernoulli_trapezoid_kernels_positive_w
import Theorems.hex_02.hex_e9.Thm_QuadraturePeanoGrussEuler_sq_nonneg_int

open QuadraturePeanoGrussEuler

theorem solution (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    let W := p * (q - p);
    let D := (q - 2 * p) ^ 2;
    D + 4 * W = q ^ 2 ∧
    D * (4 * W + q ^ 2) + 16 * W ^ 2 = q ^ 4 ∧
    D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) + 32 * W ^ 2 * (2 * W + q ^ 2) = 3 * q ^ 6 ∧
    D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6)
      + 256 * W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4) = 51 * q ^ 8 ∧
    4 * W ≤ q ^ 2 ∧
    16 * W ^ 2 ≤ q ^ 4 ∧
    32 * (W ^ 2 * (2 * W + q ^ 2)) ≤ 3 * q ^ 6 ∧
    256 * (W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4)) ≤ 51 * q ^ 8 ∧
    D ≤ q ^ 2 ∧
    D * (4 * W + q ^ 2) ≤ q ^ 4 ∧
    D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) ≤ 3 * q ^ 6 ∧
    D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6) ≤ 51 * q ^ 8 := by
  dsimp only
  have htrap := bernoulli_trapezoid_kernels_positive_w p q hp0 hpq
  have hmid := bernoulli_midpoint_kernels_positive_w p q hp0 hpq
  have hW : 0 ≤ p * (q - p) := htrap.2.2.2.2.1
  have hW2 : 0 ≤ (p * (q - p)) ^ 2 := sq_nonneg_int _
  have hD : 0 ≤ (q - 2 * p) ^ 2 := sq_nonneg_int _
  have hT6 : 0 ≤ (p * (q - p)) ^ 2 * (2 * (p * (q - p)) + q ^ 2) := htrap.2.2.2.2.2.1
  have hT8 : 0 ≤ (p * (q - p)) ^ 2 * (3 * (p * (q - p)) ^ 2 + 4 * (p * (q - p)) * q ^ 2 + 2 * q ^ 4) :=
    htrap.2.2.2.2.2.2
  have hM4 : 0 ≤ (q - 2 * p) ^ 2 * (4 * (p * (q - p)) + q ^ 2) := hmid.2.2.2.2.1
  have hM6 : 0 ≤ (q - 2 * p) ^ 2 * (16 * (p * (q - p)) ^ 2 + 12 * (p * (q - p)) * q ^ 2 + 3 * q ^ 4) :=
    hmid.2.2.2.2.2.1
  have hM8 : 0 ≤ (q - 2 * p) ^ 2 * (192 * (p * (q - p)) ^ 3 + 304 * (p * (q - p)) ^ 2 * q ^ 2
      + 204 * (p * (q - p)) * q ^ 4 + 51 * q ^ 6) := hmid.2.2.2.2.2.2
  have id2 : (q - 2 * p) ^ 2 + 4 * (p * (q - p)) = q ^ 2 := by grind
  have id4 : (q - 2 * p) ^ 2 * (4 * (p * (q - p)) + q ^ 2) + 16 * (p * (q - p)) ^ 2 = q ^ 4 := by grind
  have id6 : (q - 2 * p) ^ 2 * (16 * (p * (q - p)) ^ 2 + 12 * (p * (q - p)) * q ^ 2 + 3 * q ^ 4)
      + 32 * (p * (q - p)) ^ 2 * (2 * (p * (q - p)) + q ^ 2) = 3 * q ^ 6 := by grind
  have id8 : (q - 2 * p) ^ 2 * (192 * (p * (q - p)) ^ 3 + 304 * (p * (q - p)) ^ 2 * q ^ 2
      + 204 * (p * (q - p)) * q ^ 4 + 51 * q ^ 6)
      + 256 * (p * (q - p)) ^ 2 * (3 * (p * (q - p)) ^ 2 + 4 * (p * (q - p)) * q ^ 2 + 2 * q ^ 4)
      = 51 * q ^ 8 := by grind
  have h32T6 : 0 ≤ 32 * ((p * (q - p)) ^ 2 * (2 * (p * (q - p)) + q ^ 2)) := Int.mul_nonneg (by omega) hT6
  have h256T8 : 0 ≤ 256 * ((p * (q - p)) ^ 2 * (3 * (p * (q - p)) ^ 2 + 4 * (p * (q - p)) * q ^ 2 + 2 * q ^ 4)) :=
    Int.mul_nonneg (by omega) hT8
  have hassoc6 : 32 * (p * (q - p)) ^ 2 * (2 * (p * (q - p)) + q ^ 2)
      = 32 * ((p * (q - p)) ^ 2 * (2 * (p * (q - p)) + q ^ 2)) := by grind
  have hassoc8 : 256 * (p * (q - p)) ^ 2 * (3 * (p * (q - p)) ^ 2 + 4 * (p * (q - p)) * q ^ 2 + 2 * q ^ 4)
      = 256 * ((p * (q - p)) ^ 2 * (3 * (p * (q - p)) ^ 2 + 4 * (p * (q - p)) * q ^ 2 + 2 * q ^ 4)) := by grind
  refine ⟨id2, id4, id6, id8, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
