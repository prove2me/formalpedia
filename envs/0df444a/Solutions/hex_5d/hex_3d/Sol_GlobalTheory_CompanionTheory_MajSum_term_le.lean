-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajSum.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:34.278965+00:00
-- url     : https://prove2.me/submissions/1bcb4085-be85-49fe-a27e-477916088b1d

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum
namespace GlobalTheory.CompanionTheory.MajSum
theorem _root_.solution {x y z c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hc : 1 ≤ c) :
    ((1 + x / c + y / c) ^ 3 * (1 + z / c) ^ 2)⁻¹ ≤
      c ^ 5 * (((1 + x) ^ (3 / 2 : ℝ))⁻¹ * (((1 + y) ^ (3 / 2 : ℝ))⁻¹ * ((1 + z) ^ (2 : ℝ))⁻¹)) := by
  have hc0 : 0 < c := by linarith
  have hX : 0 < 1 + x := by linarith
  have hY : 0 < 1 + y := by linarith
  have hZ : 0 < 1 + z := by linarith
  have hS : 0 < 1 + x + y := by linarith
  have h1 : (1 + x) ^ (3 / 2 : ℝ) * (1 + y) ^ (3 / 2 : ℝ) ≤ (1 + x + y) ^ 3 := by
    rw [← Real.mul_rpow hX.le hY.le]
    have hle : (1 + x) * (1 + y) ≤ (1 + x + y) ^ 2 := by nlinarith [mul_nonneg hx hy]
    calc ((1 + x) * (1 + y)) ^ (3 / 2 : ℝ)
        ≤ ((1 + x + y) ^ 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (1 + x + y) ^ 3 := by
          rw [← Real.rpow_natCast (1 + x + y) 2, ← Real.rpow_mul hS.le,
            ← Real.rpow_natCast (1 + x + y) 3]
          norm_num
  have h2 : 1 + x + y ≤ c * (1 + x / c + y / c) := by
    have : c * (1 + x / c + y / c) = c + x + y := by field_simp
    rw [this]; linarith
  have h3 : 1 + z ≤ c * (1 + z / c) := by
    have : c * (1 + z / c) = c + z := by field_simp
    rw [this]; linarith
  have hP : 0 < 1 + x / c + y / c := by positivity
  have hQ : 0 < 1 + z / c := by positivity
  have h4 : (1 + x + y) ^ 3 ≤ (c * (1 + x / c + y / c)) ^ 3 :=
    pow_le_pow_left₀ hS.le h2 3
  have h5 : (1 + z) ^ 2 ≤ (c * (1 + z / c)) ^ 2 := pow_le_pow_left₀ hZ.le h3 2
  have hA : 0 < (1 + x) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hB : 0 < (1 + y) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hY _
  have hC : 0 < (1 + z) ^ (2 : ℝ) := Real.rpow_pos_of_pos hZ _
  have hC' : (1 + z) ^ (2 : ℝ) = (1 + z) ^ 2 := by
    rw [← Real.rpow_natCast (1 + z) 2]; norm_num
  have key : (1 + x) ^ (3 / 2 : ℝ) * ((1 + y) ^ (3 / 2 : ℝ) * (1 + z) ^ (2 : ℝ)) ≤
      c ^ 5 * ((1 + x / c + y / c) ^ 3 * (1 + z / c) ^ 2) := by
    rw [hC', ← mul_assoc]
    calc (1 + x) ^ (3 / 2 : ℝ) * (1 + y) ^ (3 / 2 : ℝ) * (1 + z) ^ 2
        ≤ (c * (1 + x / c + y / c)) ^ 3 * (c * (1 + z / c)) ^ 2 :=
          mul_le_mul (h1.trans h4) h5 (by positivity) (by positivity)
      _ = c ^ 5 * ((1 + x / c + y / c) ^ 3 * (1 + z / c) ^ 2) := by ring
  have hD : 0 < (1 + x / c + y / c) ^ 3 * (1 + z / c) ^ 2 := by positivity
  have hE : 0 < (1 + x) ^ (3 / 2 : ℝ) * ((1 + y) ^ (3 / 2 : ℝ) * (1 + z) ^ (2 : ℝ)) := by
    positivity
  have hinv : ((1 + x) ^ (3 / 2 : ℝ))⁻¹ * (((1 + y) ^ (3 / 2 : ℝ))⁻¹ * ((1 + z) ^ (2 : ℝ))⁻¹) =
      ((1 + x) ^ (3 / 2 : ℝ) * ((1 + y) ^ (3 / 2 : ℝ) * (1 + z) ^ (2 : ℝ)))⁻¹ := by
    rw [mul_inv, mul_inv]
  rw [hinv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hD hE]
  linarith
end GlobalTheory.CompanionTheory.MajSum
