-- Prove2me | solution 1 for GlobalTheory.deep_exponent_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:36.631528+00:00
-- url     : https://prove2.me/submissions/23b004ac-bfda-4595-a38d-fd200d017bd6

import Mathlib
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepRegionExponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (X τ be n g : ℝ) (q : ℕ) (hX : 16 ≤ X) (hq : 1 ≤ q) (hτ : 0 < τ)
    (hτX : τ ≤ X⁻¹ ^ (11 * q)) (hbe0 : 0 ≤ be) (hbe : be ≤ X ^ 6) (hn0 : 0 ≤ n) (hn : n ≤ X)
    (hg0 : 0 ≤ g) (hg : g ≤ X) :
    (X ^ (96 * q) * (2 * τ) ^ 16) * ((6 * be) * Real.exp 1 * (289 * n / τ ^ 4)) * g ^ 2 * X
      ≤ Real.exp (-1) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = X ^ q := ⟨_, rfl⟩
  have hXY : X ≤ Y := by
    rw [hYdef]; simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ X) hq
  have hY16 : 16 ≤ Y := le_trans hX hXY
  have hY0 : 0 < Y := by linarith
  have hτY : τ * Y ^ 11 ≤ 1 := by
    have h1 : X⁻¹ ^ (11 * q) * Y ^ 11 = 1 := by
      rw [hYdef, ← pow_mul, inv_pow, mul_comm q 11]
      exact inv_mul_cancel₀ (by positivity)
    calc τ * Y ^ 11 ≤ X⁻¹ ^ (11 * q) * Y ^ 11 := by gcongr
      _ = 1 := h1
  have hA : Y ^ 96 * τ ^ 12 * Y ^ 36 ≤ 1 := by
    have e : Y ^ 96 * τ ^ 12 * Y ^ 36 = (τ * Y ^ 11) ^ 12 := by ring
    rw [e]
    exact pow_le_one₀ (by positivity) hτY
  have hB : be * n * g ^ 2 * X ≤ Y ^ 10 :=
    calc be * n * g ^ 2 * X ≤ X ^ 6 * X * X ^ 2 * X := by gcongr
      _ = X ^ 10 := by ring
      _ ≤ Y ^ 10 := by gcongr
  have hC0 : 0 ≤ (Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X) := by positivity
  have hC : (Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X) * 16 ^ 26 ≤ 1 :=
    calc (Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X) * 16 ^ 26
        ≤ (Y ^ 96 * τ ^ 12) * Y ^ 10 * Y ^ 26 := by gcongr
      _ = Y ^ 96 * τ ^ 12 * Y ^ 36 := by ring
      _ ≤ 1 := hA
  have hE : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hE' : 1 / 3 ≤ Real.exp (-1) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos 1) hE.le
    rwa [Real.exp_neg, ← one_div]
  have hXq : X ^ (96 * q) = Y ^ 96 := by rw [hYdef, ← pow_mul, mul_comm]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have e : Y ^ 96 * (2 * τ) ^ 16 * (6 * be * Real.exp 1 * (289 * n / τ ^ 4)) * g ^ 2 * X
      = (2 ^ 16 * 6 * 289) * Real.exp 1 * ((Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X)) := by
    field_simp
  rw [hXq, e]
  calc (2 ^ 16 * 6 * 289) * Real.exp 1 * ((Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X))
      ≤ (2 ^ 16 * 6 * 289) * 3 * ((Y ^ 96 * τ ^ 12) * (be * n * g ^ 2 * X)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE.le (by norm_num)) hC0
    _ ≤ 1 / 3 := by norm_num at hC ⊢; linarith
    _ ≤ Real.exp (-1) := hE'
end GlobalTheory
