-- Prove2me | solution 1 for Nikodym.Params.prod_Q_pow_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:19:57.981644+00:00
-- url     : https://prove2.me/submissions/410c1c15-1a90-49e2-982c-83cfc04a6907

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_a8.hex_77.Thm_Nikodym_Params_sum_inv_two_pow
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
import Theorems.hex_39.hex_5b.Thm_Nikodym_Params_Q_ge_half_rpow

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    (∏ i ∈ Ico 1 h, ((Q n q i : ℝ)) ^ n) ≥
      2 ^ (-(n : ℝ) * (h - 1)) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) := by
  have hh1 : 1 ≤ h := one_le_two.trans hh
  have hq1 : 1 ≤ q := one_le_q_of_threshold hq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hhalf : ∀ i ∈ Ico 1 h,
      (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2 ≤ (Q n q i : ℝ) := by
    intro i hi
    have ⟨hi1, hih⟩ := mem_Ico.1 hi
    exact Q_ge_half_rpow hn hh hq hi1 (Nat.le_sub_one_of_lt hih)
  have hterm : ∀ i ∈ Ico 1 h,
      ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n ≤ (Q n q i : ℝ) ^ n := by
    intro i hi
    exact pow_le_pow_left₀ (by positivity) (hhalf i hi) _
  have hprod := prod_le_prod (fun i _hi ↦ by positivity) hterm
  have hdiv :
      ∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n =
        (∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))) ^ n) /
          ∏ i ∈ Ico 1 h, (2 : ℝ) ^ n := by
    simp_rw [div_pow]
    rw [prod_div_distrib]
  have hpows : ∀ i ∈ Ico 1 h,
      ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))) ^ n = (q : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) := by
    intro i _hi
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg q)]
    congr 1
    calc
      1 / ((n : ℝ) * 2 ^ i) * n = (n : ℝ) / ((n : ℝ) * 2 ^ i) := by ring
      _ = 1 / (2 : ℝ) ^ i := by field
      _ = ((2 : ℝ)⁻¹) ^ i := by rw [one_div, inv_pow]
  have hsum := rpow_sum_of_pos (Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1))
    (fun i : ℕ ↦ ((2 : ℝ)⁻¹) ^ i) (Ico 1 h)
  have hcard : #(Ico 1 h) = h - 1 := Nat.card_Ico _ _
  have hden : ∏ i ∈ Ico 1 h, (2 : ℝ) ^ n = (2 : ℝ) ^ (n * (h - 1)) := by
    rw [prod_const, hcard, ← pow_mul]
  calc
    ∏ i ∈ Ico 1 h, ((Q n q i : ℝ) ^ n) ≥
        ∏ i ∈ Ico 1 h, ((q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) / 2) ^ n := hprod
    _ = (∏ i ∈ Ico 1 h, (q : ℝ) ^ ((2 : ℝ)⁻¹ ^ i)) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [hdiv, prod_congr rfl hpows, hden]
    _ = (q : ℝ) ^ (∑ i ∈ Ico 1 h, ((2 : ℝ)⁻¹) ^ i) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [hsum]
    _ = (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) / (2 : ℝ) ^ (n * (h - 1)) := by
        rw [sum_inv_two_pow hh1]
    _ = 2 ^ (-(n : ℝ) * (h - 1)) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (h - 1)) := by
        have h2 : 0 ≤ (2 : ℝ) := zero_le_two
        rw [div_eq_inv_mul, ← rpow_natCast (2 : ℝ), ← rpow_neg h2]
        congr 2
        rw [Nat.cast_mul, Nat.cast_sub hh1, Nat.cast_one]
        ring
end Nikodym.Params
