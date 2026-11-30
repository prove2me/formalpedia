-- Prove2me | solution 1 for N4Code.lin_cumulative_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:43.491869+00:00
-- url     : https://prove2.me/submissions/ae1cb478-885e-45b3-9f82-3826c6d98f24

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_13.hex_0a.Thm_N4Code_lin_lambda_diff_one_column
import Theorems.hex_04.hex_35.Thm_N4Code_lin_Psi_real
import Theorems.hex_06.hex_cc.Thm_N4Code_abel_sum
import Theorems.hex_8d.hex_1b.Thm_N4Code_r_pos
import Theorems.hex_a0.hex_66.Thm_N4Code_r_pow_sub_pos


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (hge : ∀ d ∈ Finset.Icc 1 n, linPsi C t d ≥ 0)
    (hgt : ∃ d ∈ Finset.Icc 1 n, linPsi C t d > 0) :
    UniversalStrictBetter C' C := by
  intro ε hε0 hε1
  apply sub_pos.mp
  rw [lin_lambda_diff_one_column C C' t hcol hcol' hsame ε hε0 hε1]
  have hSum : (0 : ℝ) < ∑ d ∈ Finset.Icc 1 n,
      ((linAlpha3 C t d : ℝ) - (linAlpha5 C t (d - 1) : ℝ)) * (ε / (1 - ε)) ^ (d - 1) := by
    rw [abel_sum (fun i => (linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ)) (ε / (1 - ε))]
    by_cases hn : n = 0
    · subst n
      exfalso
      rcases hgt with ⟨d, hd, _⟩
      simp at hd
    · have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      have hC_nonneg : ∀ d ∈ Finset.Icc 1 (n - 1),
          0 ≤ (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
            ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd2 : d ≤ n - 1 := (Finset.mem_Icc.mp hd).2
        have hdn : d ≤ n := by omega
        rw [lin_Psi_real C t d hd1]
        have hPd : 0 ≤ (linPsi C t d : ℝ) := by
          exact_mod_cast hge d (by simp [Finset.mem_Icc, hd1, hdn])
        exact mul_nonneg hPd (le_of_lt (r_pow_sub_pos hε0 hε1 hd1))
      have hterm1 : 0 ≤ (∑ i ∈ Finset.Icc 1 n,
          ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) * (ε / (1 - ε)) ^ (n - 1) := by
        rw [lin_Psi_real C t n hn1]
        have hPn : 0 ≤ (linPsi C t n : ℝ) := by
          exact_mod_cast hge n (by simp [Finset.mem_Icc, hn1])
        exact mul_nonneg hPn (pow_nonneg (le_of_lt (r_pos hε0 hε1)) (n - 1))
      have hterm2 : 0 ≤ ∑ d ∈ Finset.Icc 1 (n - 1),
          (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
            ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d) := by
        exact Finset.sum_nonneg hC_nonneg
      rcases hgt with ⟨d0, hd0mem, hd0gt⟩
      have hd01 : 1 ≤ d0 := (Finset.mem_Icc.mp hd0mem).1
      have hd0n : d0 ≤ n := (Finset.mem_Icc.mp hd0mem).2
      by_cases hd0eq : d0 = n
      · have hterm1' : 0 < (∑ i ∈ Finset.Icc 1 n,
            ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) * (ε / (1 - ε)) ^ (n - 1) := by
          rw [lin_Psi_real C t n hn1]
          have hPn : 0 < (linPsi C t n : ℝ) := by
            have hgtn : linPsi C t n > 0 := by
              simpa [hd0eq] using hd0gt
            exact_mod_cast hgtn
          exact mul_pos hPn (pow_pos (r_pos hε0 hε1) (n - 1))
        have hsum0 : 0 < (∑ i ∈ Finset.Icc 1 n,
            ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) * (ε / (1 - ε)) ^ (n - 1) +
            ∑ d ∈ Finset.Icc 1 (n - 1),
              (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
                ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d) := by
          linarith
        exact hsum0
      · have hd0lt : d0 ≤ n - 1 := by omega
        have hterm2' : 0 < ∑ d ∈ Finset.Icc 1 (n - 1),
            (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
              ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d) := by
          apply Finset.sum_pos'
          · intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd2 : d ≤ n - 1 := (Finset.mem_Icc.mp hd).2
            have hdn : d ≤ n := by omega
            rw [lin_Psi_real C t d hd1]
            have hPd : 0 ≤ (linPsi C t d : ℝ) := by
              exact_mod_cast hge d (by simp [Finset.mem_Icc, hd1, hdn])
            exact mul_nonneg hPd (le_of_lt (r_pow_sub_pos hε0 hε1 hd1))
          · refine ⟨d0, ?_, ?_⟩
            · exact Finset.mem_Icc.mpr ⟨hd01, hd0lt⟩
            · rw [lin_Psi_real C t d0 hd01]
              have hPd : 0 < (linPsi C t d0 : ℝ) := by
                exact_mod_cast hd0gt
              exact mul_pos hPd (r_pow_sub_pos hε0 hε1 hd01)
        have hsum0 : 0 < (∑ i ∈ Finset.Icc 1 n,
            ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) * (ε / (1 - ε)) ^ (n - 1) +
            ∑ d ∈ Finset.Icc 1 (n - 1),
              (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
                ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d) := by
          linarith
        exact hsum0
  have hpos : 0 < ((1 - ε) ^ n / 4) * (1 - ε / (1 - ε)) := by
    have hden : 0 < 1 - ε := by linarith
    have h1 : 0 < (1 - ε) ^ n := pow_pos hden n
    have h2 : 0 < (1 : ℝ) - ε / (1 - ε) := by
      have hε0' : 0 < ε / (1 - ε) := div_pos hε0 hden
      have hε1' : ε / (1 - ε) < 1 := by
        rw [div_lt_one hden]
        linarith
      linarith
    positivity
  exact mul_pos hpos hSum
end N4Code
