-- Prove2me | solution 1 for ElliottHalberstam.diagonalRoot_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:30:05.698345+00:00
-- url     : https://prove2.me/submissions/2e5bdc25-3212-466e-8350-8779f88c0261

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
import Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
import Theorems.hex_bd.hex_f7.Thm_ElliottHalberstam_sum_diagonalRoot_sq_le

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, diagonalRoot x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
        C * x / Real.log x ^ A := by
  obtain ⟨K, hK, hk⟩ := absorb 7 hθ (show 0 < A + A by linarith)
  refine ⟨√(192 * (16 + 20 * K)), by positivity, fun x hx ↦ ?_⟩
  let L := Real.log x
  let D := ⌊L ^ (A + A + 7)⌋₊
  let Q := ⌊x ^ θ⌋₊
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hQ : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hQx : (Q : ℝ) ≤ x := hQ.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hθ.le).trans_eq (Real.rpow_one x))
  have hR : (0 : ℝ) < (max 1 D : ℕ) := by exact_mod_cast (show 0 < max 1 D by omega)
  have hd : L ^ (A + A + 7) ≤ 2 * ((max 1 D : ℕ) : ℝ) := by
    have h₁ : L ^ (A + A + 7) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₂ : (D : ℝ) ≤ (max 1 D : ℕ) := by exact_mod_cast le_max_right 1 D
    have h₃ : (1 : ℝ) ≤ (max 1 D : ℕ) := by exact_mod_cast le_max_left 1 D
    linarith
  have h₁ : L ^ 7 * (8 * x / (max 1 D : ℕ)) ≤ 16 * (x / L ^ (A + A)) := by
    calc
      _ ≤ L ^ 7 * (8 * x / (L ^ (A + A + 7) / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hL, show L ^ (7 : ℝ) = L ^ (7 : ℕ) by simp]
        field_simp
        ring
  have h₂ : L ^ 7 * Q ≤ K * (x / L ^ (A + A)) :=
    (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ L ^ 7)).trans (hk x hx)
  have hb : L ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q) ≤
      (16 + 20 * K) * (x / L ^ (A + A)) := by linarith only [h₁, h₂]
  have hs := (sum_diagonalRoot_sq_le hx D Q hQx).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  change (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ≤ √(192 * (16 + 20 * K)) * x / L ^ A
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hs.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.rpow_add hL]
  ring
