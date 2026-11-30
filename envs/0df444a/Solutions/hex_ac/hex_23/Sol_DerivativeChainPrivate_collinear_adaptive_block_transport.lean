-- Prove2me | solution 1 for DerivativeChainPrivate.collinear_adaptive_block_transport
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T04:10:42.47841+00:00
-- url     : https://prove2.me/submissions/1a363af9-e2ff-44db-8545-adc7cda27604

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution (r n : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (D σ : ℕ → ℝ)
    (hD1 : D 1 = 0)
    (hD_nn : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ D m)
    (hσ_nn : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ σ m)
    (hcomp : ∀ m, 2 ≤ m → m ≤ n →
      (((m : ℝ) - 2) / ((m : ℝ) + 1)) * D m ≤ D (m - 1))
    (hgini : ∀ m, 2 ≤ m → m ≤ n →
      D m ≤ (m : ℝ) * Real.sqrt (((m : ℝ) ^ 2 - 1) / 3) * σ m)
    (hvar : ∀ m, 2 ≤ m → m ≤ n →
      (σ (m - 1)) ^ 2 ≤ (((m : ℝ) - 2) / ((m : ℝ) - 1)) * (σ m) ^ 2) :
    ∑ m ∈ Finset.Icc (r + 1) n, ((D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) ≤
      2 * Real.sqrt 3 * (σ n - σ r) := by
  have hstep : ∀ m ∈ Finset.Icc (r + 1) n,
      (D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        2 * Real.sqrt 3 * (σ m - σ (m - 1)) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hmr, hmn⟩
    have hm2 : 2 ≤ m := by omega
    have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2_1_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have hσm : 0 ≤ σ m := hσ_nn m (by omega) hmn
    have hσm1 : 0 ≤ σ (m - 1) := hσ_nn (m - 1) (by omega) (by omega)
    have hDm : 0 ≤ D m := hD_nn m (by omega) hmn
    have h1 : D m - D (m - 1) ≤ (3 / ((m : ℝ) + 1)) * D m := by
      have hc := hcomp m hm2 hmn
      have hid : D m - (((m : ℝ) - 2) / ((m : ℝ) + 1)) * D m = (3 / ((m : ℝ) + 1)) * D m := by
        field_simp; ring
      linarith
    have h2 : (D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        (Real.sqrt 3 / Real.sqrt ((m : ℝ) ^ 2 - 1)) * σ m := by
      have hg := hgini m hm2 hmn
      have hprod : (3 / ((m : ℝ) + 1)) * D m ≤
          (3 / ((m : ℝ) + 1)) * ((m : ℝ) * Real.sqrt (((m : ℝ) ^ 2 - 1) / 3) * σ m) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      have hdiv : (D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          ((3 / ((m : ℝ) + 1)) * ((m : ℝ) * Real.sqrt (((m : ℝ) ^ 2 - 1) / 3) * σ m)) /
            ((m : ℝ) * ((m : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (h1.trans hprod) (by positivity)
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsqm_pos : 0 < Real.sqrt ((m : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr hm2_1_pos
      have hsqm_sq : (Real.sqrt ((m : ℝ) ^ 2 - 1)) ^ 2 = (m : ℝ) ^ 2 - 1 :=
        Real.sq_sqrt hm2_1_pos.le
      have heq :
          ((3 / ((m : ℝ) + 1)) * ((m : ℝ) * Real.sqrt (((m : ℝ) ^ 2 - 1) / 3) * σ m)) /
            ((m : ℝ) * ((m : ℝ) - 1)) =
          (Real.sqrt 3 / Real.sqrt ((m : ℝ) ^ 2 - 1)) * σ m := by
        rw [Real.sqrt_div hm2_1_pos.le]
        field_simp
        rw [hsq3, hsqm_sq]; ring
      rwa [heq] at hdiv
    -- Show σ m / (2 * √(m^2 - 1)) ≤ σ m - σ (m - 1)
    have h3 : σ m / (2 * Real.sqrt ((m : ℝ) ^ 2 - 1)) ≤ σ m - σ (m - 1) := by
      have hv := hvar m hm2 hmn
      have hσ_le : σ (m - 1) ≤ σ m := by
        have hfrac : ((m : ℝ) - 2) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1_pos).mpr (by linarith)
        have hsq : (σ (m - 1)) ^ 2 ≤ (σ m) ^ 2 := by nlinarith
        nlinarith
      have hsq_diff : (σ m) ^ 2 / ((m : ℝ) - 1) ≤ (σ m) ^ 2 - (σ (m - 1)) ^ 2 := by
        have hid : (σ m) ^ 2 - (((m : ℝ) - 2) / ((m : ℝ) - 1)) * (σ m) ^ 2 =
            (σ m) ^ 2 / ((m : ℝ) - 1) := by
          field_simp; ring
        linarith
      have hsum_le : σ m + σ (m - 1) ≤ 2 * σ m := by linarith
      have hmul_le : (σ m - σ (m - 1)) * (2 * σ m) ≥ (σ m) ^ 2 / ((m : ℝ) - 1) := by
        have hdiff_nn : 0 ≤ σ m - σ (m - 1) := sub_nonneg.mpr hσ_le
        have hprod : (σ m - σ (m - 1)) * (σ m + σ (m - 1)) = (σ m) ^ 2 - (σ (m - 1)) ^ 2 := by ring
        nlinarith
      by_cases hσ0 : σ m = 0
      · rw [hσ0] at hσ_le ⊢
        have h0 : σ (m - 1) = 0 := le_antisymm hσ_le hσm1
        rw [h0]; simp
      · have hσ_pos : 0 < σ m := lt_of_le_of_ne hσm (Ne.symm hσ0)
        have hstep1 : σ m / (2 * ((m : ℝ) - 1)) ≤ σ m - σ (m - 1) := by
          rw [div_le_iff₀ (by positivity)]
          have : (σ m) ^ 2 / ((m : ℝ) - 1) * ((m : ℝ) - 1) = (σ m) ^ 2 := by field_simp
          nlinarith
        have hden : (m : ℝ) - 1 ≤ Real.sqrt ((m : ℝ) ^ 2 - 1) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hstep2 : σ m / (2 * Real.sqrt ((m : ℝ) ^ 2 - 1)) ≤ σ m / (2 * ((m : ℝ) - 1)) :=
          div_le_div_of_nonneg_left hσm (by positivity) (by linarith)
        exact hstep2.trans hstep1
    have h4 : (Real.sqrt 3 / Real.sqrt ((m : ℝ) ^ 2 - 1)) * σ m =
        2 * Real.sqrt 3 * (σ m / (2 * Real.sqrt ((m : ℝ) ^ 2 - 1))) := by ring
    have h2s3 : 0 ≤ 2 * Real.sqrt 3 := by positivity
    calc
      (D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1))
          ≤ (Real.sqrt 3 / Real.sqrt ((m : ℝ) ^ 2 - 1)) * σ m := h2
      _ = 2 * Real.sqrt 3 * (σ m / (2 * Real.sqrt ((m : ℝ) ^ 2 - 1))) := h4
      _ ≤ 2 * Real.sqrt 3 * (σ m - σ (m - 1)) := mul_le_mul_of_nonneg_left h3 h2s3
  have htelesc : ∀ N : ℕ, r ≤ N →
      ∑ m ∈ Finset.Icc (r + 1) N, (σ m - σ (m - 1)) = σ N - σ r := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [Finset.Icc_eq_empty (by omega : ¬ r + 1 ≤ r)]
    | succ k hk ih =>
      have hIcc : Finset.Icc (r + 1) (k + 1) = insert (k + 1) (Finset.Icc (r + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  calc
    ∑ m ∈ Finset.Icc (r + 1) n, ((D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1)))
        ≤ ∑ m ∈ Finset.Icc (r + 1) n, (2 * Real.sqrt 3 * (σ m - σ (m - 1))) :=
          Finset.sum_le_sum hstep
    _ = 2 * Real.sqrt 3 * ∑ m ∈ Finset.Icc (r + 1) n, (σ m - σ (m - 1)) := by
          rw [← Finset.mul_sum]
    _ = 2 * Real.sqrt 3 * (σ n - σ r) := by rw [htelesc n hrn]

