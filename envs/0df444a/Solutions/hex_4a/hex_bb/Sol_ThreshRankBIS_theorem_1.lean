-- Prove2me | solution 1 for ThreshRankBIS.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:51:55.783364+00:00
-- url     : https://prove2.me/submissions/ffdbad95-5b7c-40ac-bc52-4e76939be734
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ba.hex_67.Def_ThreshRankBIS_countInput
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Theorems.hex_70.hex_bf.Thm_ThreshRankBIS_corollary_13

section
set_option autoImplicit false
open Finset QuantumPRC

open ThreshRankBIS in
theorem ThreshRankBIS.chk_theorem_1 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (lam0 : ℝ) (hlam0 : 0 < lam0) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : CritWinSpin.RandMachine, ∃ c : ℝ, 0 < c ∧
      (∀ (n d : ℕ) (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
        C * Real.log ((n : ℝ) + 1) ≤ d →
        ∀ lam : ℚ, lam0 ≤ lam → ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
          3 / 4 ≤ successProb M (countInput n E lam ε) (goodCount (hardcoreZ E lam) ε) ∧
          (M.time (countInput n E lam ε) : ℝ) ≤
            c * (2 : ℝ) ^ (c * (thresholdRank ρ E d : ℝ)) *
              ((n : ℝ) + bitLen lam ε + 1 / (ε : ℝ)) ^ c) ∧
      (∀ c' : ℝ, 0 < c' → ∃ c'' : ℝ, 0 < c'' ∧
        ∀ (n d : ℕ) (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
          C * Real.log ((n : ℝ) + 1) ≤ d →
          (thresholdRank ρ E d : ℝ) ≤ c' * Real.log ((n : ℝ) + 1) →
          ∀ lam : ℚ, lam0 ≤ lam → ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
            (M.time (countInput n E lam ε) : ℝ) ≤
              c'' * ((n : ℝ) + bitLen lam ε + 1 / (ε : ℝ)) ^ c'') := by
  obtain ⟨a, ha, Mc, Ms, c0, hc0, h⟩ := ThreshRankBIS.corollary_13.1 ρ hρ0 hρ1 lam0 hlam0
  set c := c0 * (2:ℝ) ^ c0 with hc
  have h2c : (1:ℝ) ≤ (2:ℝ) ^ c0 := Real.one_le_rpow one_le_two hc0.le
  have hcc0 : c0 ≤ c := le_mul_of_one_le_right hc0.le h2c
  have hc_pos : 0 < c := lt_of_lt_of_le hc0 hcc0
  have hX : ∀ (n : ℕ) (lam ε : ℚ), 0 < ε → ε ≤ 1 →
      (n:ℝ) + 1 ≤ (n : ℝ) + bitLen lam ε + 1 / (ε : ℝ) := by
    intro n lam ε hε hε1
    have h1 : (1:ℝ) ≤ 1 / (ε:ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hε), one_mul]; exact_mod_cast hε1
    have h2 : (0:ℝ) ≤ (bitLen lam ε : ℝ) := Nat.cast_nonneg _
    linarith
  have main : ∀ (n d : ℕ) (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
      (1 / a) * Real.log ((n : ℝ) + 1) ≤ d →
      ∀ lam : ℚ, lam0 ≤ lam → ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        3 / 4 ≤ successProb Mc (countInput n E lam ε) (goodCount (hardcoreZ E lam) ε) ∧
        (Mc.time (countInput n E lam ε) : ℝ) ≤
          c * (2 : ℝ) ^ (c * (thresholdRank ρ E d : ℝ)) *
            ((n : ℝ) + bitLen lam ε + 1 / (ε : ℝ)) ^ c := by
    intro n d E hreg hd hn hC lam hlam ε hε hε1
    obtain ⟨h1, _, h3, _⟩ := h n d E hreg hd hn lam hlam ε hε hε1
    refine ⟨h1, h3.trans ?_⟩
    have hv : (n:ℝ) * Real.exp (-(a * d)) ≤ 1 := by
      have h4 : Real.log ((n:ℝ)+1) ≤ a * d := by
        have := mul_le_mul_of_nonneg_left hC ha.le
        have e : a * (1 / a * Real.log ((n:ℝ)+1)) = Real.log ((n:ℝ)+1) := by field_simp
        linarith
      have h5 : Real.exp (-(a * d)) ≤ ((n:ℝ)+1)⁻¹ := by
        rw [← Real.exp_log (show (0:ℝ) < ((n:ℝ)+1)⁻¹ by positivity), Real.exp_le_exp,
          Real.log_inv]
        linarith
      refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    set k : ℝ := (thresholdRank ρ E d : ℝ)
    have hk : 0 ≤ k := Nat.cast_nonneg _
    set X := (n : ℝ) + bitLen lam ε + 1 / (ε : ℝ) with hXdef
    have hX1 : 1 ≤ X := by
      have := hX n lam ε hε hε1
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have e1 : (2:ℝ) ^ (c0 * (k + n * Real.exp (-(a * d)))) ≤ (2:ℝ) ^ c0 * (2:ℝ) ^ (c * k) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h6 := mul_le_mul_of_nonneg_left hv hc0.le
      have h7 := mul_le_mul_of_nonneg_right hcc0 hk
      rw [mul_add]; linarith
    have e2 : X ^ c0 ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX1 hcc0
    have e3 : c0 * (2:ℝ) ^ (c0 * (k + n * Real.exp (-(a * d)))) ≤ c * (2:ℝ) ^ (c * k) := by
      refine (mul_le_mul_of_nonneg_left e1 hc0.le).trans (le_of_eq ?_)
      ring
    exact mul_le_mul e3 e2 (Real.rpow_nonneg (le_trans zero_le_one hX1) _)
      (mul_nonneg hc_pos.le (Real.rpow_nonneg zero_le_two _))
  refine ⟨1 / a, by positivity, Mc, c, hc_pos, main, ?_⟩
  intro c' hc'
  have hcc' : 0 < c * c' := mul_pos hc_pos hc'
  refine ⟨c * c' + c, by linarith, ?_⟩
  intro n d E hreg hd hn hC hk lam hlam ε hε hε1
  have h3 := (main n d E hreg hd hn hC lam hlam ε hε hε1).2
  refine h3.trans ?_
  set k : ℝ := (thresholdRank ρ E d : ℝ)
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hX' := hX n lam ε hε hε1
  set X := (n : ℝ) + bitLen lam ε + 1 / (ε : ℝ) with hXdef
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have e1 : (2:ℝ) ^ (c * k) ≤ X ^ (c * c') := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    have hlx : Real.log ((n:ℝ)+1) ≤ Real.log X := Real.log_le_log (by positivity) hX'
    have h1 : Real.log 2 * (c * k) ≤ c * k := by
      have := mul_le_mul_of_nonneg_right hl2 (mul_nonneg hc_pos.le hk0); linarith
    have h2 : k ≤ c' * Real.log X := hk.trans (mul_le_mul_of_nonneg_left hlx hc'.le)
    have h4 := mul_le_mul_of_nonneg_left h2 hc_pos.le
    nlinarith
  calc c * (2:ℝ) ^ (c * k) * X ^ c ≤ c * X ^ (c * c') * X ^ c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hc_pos.le)
          (Real.rpow_nonneg hX0.le _)
    _ = c * X ^ (c * c' + c) := by rw [mul_assoc, ← Real.rpow_add hX0]
    _ ≤ (c * c' + c) * X ^ (c * c' + c) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX0.le _)
end

theorem solution : type_of% @ThreshRankBIS.chk_theorem_1 := @ThreshRankBIS.chk_theorem_1
