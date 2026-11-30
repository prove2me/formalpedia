-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:48.147768+00:00
-- url     : https://prove2.me/submissions/a52374c5-dc07-4b14-8198-0f6b5bdff4f6

import Mathlib
import Theorems.hex_18.hex_f6.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_3
import Theorems.hex_96.hex_28.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_4
import Theorems.hex_98.hex_28.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_6
import Theorems.hex_f7.hex_cd.Thm_ExactDynamicSSSP_ExpectedUpdate_totalHop_le_reach_sq
import Theorems.hex_43.hex_e0.Thm_ExactDynamicSSSP_ExpectedUpdate_window_totalHop

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.Glue62

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this

theorem cube_le (x : ℝ) (hx : 0 ≤ x) : (x + 1) ^ 3 ≤ 4 * (x ^ 3 + 1) := by
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0 : ℝ) ≤ x + 1)]

theorem ineq1 (B L Λ : ℝ) (hB0 : 0 < B) (hL1 : 1 ≤ L) (hΛ0 : 0 ≤ Λ) :
    1 + B * (L + Λ) + B * L * (L + Λ) ≤ (1 + 2 * B) * (L ^ 2 + Λ * L) := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have t1 : B * L ≤ B * L ^ 2 := mul_le_mul_of_nonneg_left hLL hB0.le
  have t2 : B * Λ ≤ B * Λ * L := by
    have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hB0.le hΛ0)
    linarith
  have t3 : 0 ≤ Λ * L := mul_nonneg hΛ0 (by linarith)
  have e1 : (1 + 2 * B) * (L ^ 2 + Λ * L) = L ^ 2 + Λ * L + 2 * (B * L ^ 2) + 2 * (B * Λ * L) := by
    ring
  have e2 : 1 + B * (L + Λ) + B * L * (L + Λ) = 1 + B * L + B * Λ + B * L ^ 2 + B * Λ * L := by
    ring
  rw [e1, e2]; linarith

end ExactDynamicSSSP.ExpectedUpdate.Glue62

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.Glue62 in
theorem solution (C : ℝ) (hC : 0 < C) (γ : ℝ) (hγ : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        n ≤ edgeCount m₀ ops t → (edgeCount m₀ ops t : ℝ) ≤ γ * n →
          expectedWork n C s m₀ ops t ≤
            ENNReal.ofReal (K * (Real.log n ^ 2 +
              ((edgeCount m₀ ops t : ℝ) - n) ^ 3 / (n : ℝ) ^ 2 * Real.log n)) := by
  obtain ⟨K3, hK3, n3, h3⟩ := lemma_6_3 C hC
  obtain ⟨K4, hK4, n4, h4⟩ := (lemma_6_4 C hC).2 (γ + 2) (by linarith)
  obtain ⟨K6, hK6, n6, h6⟩ := lemma_6_6 C hC (γ + 1) (by linarith)
  obtain ⟨Kw, hKw, nw, hw⟩ := window_totalHop C hC 0 le_rfl
  set B : ℝ := 9 * K6 + Kw with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨K3 * (1 + 2 * (K4 * (1 + 2 * B))), by positivity,
    max (max n3 n4) (max n6 (max nw 4)), ?_⟩
  intro n hn hn3 s m₀ ops t hv hmn hmγ
  have hn3' : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn4 : n4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn6 : n6 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnw : nw ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn4' : 4 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set L : ℝ := Real.log n with hL
  have hL1 : 1 ≤ L := one_le_log hn3
  have h3' := (h3 n hn3' hn3 s m₀ ops t hv).1
  generalize hm : edgeCount m₀ ops t = m at h3' hmn hmγ ⊢
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ((m : ℝ) - n) ^ 3 / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hΛ]
  have hmn' : (n : ℝ) ≤ m := by exact_mod_cast hmn
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; apply div_nonneg _ (by positivity); apply pow_nonneg; linarith
  -- uniform bound on A_i for the needed indices
  have hA : ∀ i : ℕ, n - 1 ≤ i → i ≤ m + 1 → i ≤ numPairs n →
      totalHop n C s i ≤ ENNReal.ofReal (B * n * (L + Λ)) := by
    intro i hi1 hi2 hiN
    by_cases hin : n ≤ i
    · have hiγ : (i : ℝ) ≤ (γ + 1) * n := by
        have : (i : ℝ) ≤ m + 1 := by exact_mod_cast hi2
        nlinarith
      refine (totalHop_le_reach_sq C s i).trans ((h6 n hn6 hn3 s i hin hiγ hiN).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hx0 : 0 ≤ (m : ℝ) - n := by linarith
      have hci : ((i : ℝ) - n) ^ 3 ≤ 4 * (((m : ℝ) - n) ^ 3 + 1) := by
        have h1 : (i : ℝ) - n ≤ ((m : ℝ) - n) + 1 := by
          have : (i : ℝ) ≤ m + 1 := by exact_mod_cast hi2
          linarith
        have h0 : 0 ≤ (i : ℝ) - n := by
          have : (n : ℝ) ≤ i := by exact_mod_cast hin
          linarith
        exact (pow_le_pow_left₀ h0 h1 3).trans (cube_le _ hx0)
      have hdiv : ((i : ℝ) - n) ^ 3 / n ≤ 4 * n * Λ + 4 := by
        rw [div_le_iff₀ hnpos, hΛ]
        have e : (4 * n * (((m : ℝ) - n) ^ 3 / (n : ℝ) ^ 2) + 4) * n =
            4 * ((m : ℝ) - n) ^ 3 + 4 * n := by field_simp
        rw [e]; nlinarith
      have : K6 * (n * L + ((i : ℝ) - n) ^ 3 / n) ≤ K6 * (n * L + 4 * n * Λ + 4) := by
        apply mul_le_mul_of_nonneg_left _ hK6.le; linarith
      have h4L : (4 : ℝ) ≤ 4 * n * L := by nlinarith
      calc K6 * (n * L + ((i : ℝ) - n) ^ 3 / n) ≤ K6 * (n * L + 4 * n * Λ + 4) := this
        _ ≤ K6 * (5 * n * L + 4 * n * Λ + 4 * n * L) := by
            apply mul_le_mul_of_nonneg_left _ hK6.le; linarith
        _ ≤ B * n * (L + Λ) := by
            rw [hB]; nlinarith [mul_nonneg hnpos.le hΛ0, mul_nonneg hnpos.le (by linarith : (0:ℝ) ≤ L),
              mul_nonneg (mul_nonneg hnpos.le (by linarith : (0:ℝ) ≤ L)) hKw.le,
              mul_nonneg (mul_nonneg hnpos.le hΛ0) hKw.le]
    · have hi : i = n - 1 := by omega
      have hi34 : 3 * (n : ℝ) / 4 ≤ i := by
        rw [hi, Nat.cast_sub (by omega)]
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4'
        push_cast; linarith
      have hiw : (i : ℝ) ≤ n + 0 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [zero_mul, add_zero]; exact_mod_cast (by omega : i ≤ n)
      refine (hw n hnw s i hi34 hiw hiN).trans (ENNReal.ofReal_le_ofReal ?_)
      have : Kw * n / L ≤ Kw * n * L := by
        rw [div_le_iff₀ (by linarith)]
        have hLL : 1 ≤ L * L := by nlinarith
        have := mul_le_mul_of_nonneg_left hLL (mul_nonneg hKw.le hnpos.le)
        linarith [show Kw * n * L * L = Kw * n * (L * L) by ring]
      have : Kw * n * L ≤ B * n * (L + Λ) := by
        have t1 := mul_nonneg (mul_nonneg hnpos.le (by linarith : (0:ℝ) ≤ L)) hK6.le
        have t2 := mul_nonneg (mul_nonneg hnpos.le hΛ0) hK6.le
        have t3 := mul_nonneg (mul_nonneg hnpos.le hΛ0) hKw.le
        have e : B * n * (L + Λ) = Kw * n * L + (9 * (n * L * K6) + 9 * (n * Λ * K6) + n * Λ * Kw) := by
          rw [hB]; ring
        rw [e]; linarith
      linarith
  have hCj : ∀ j ∈ Jset n m, costFunctional n C s j ≤ ENNReal.ofReal (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)) := by
    intro j hj
    simp only [Jset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj
    obtain ⟨hjm, h1, h2⟩ := hj
    have hjm1 : m ≤ j ∧ j ≤ m + 1 := by rcases hjm with rfl | rfl <;> omega
    have hjn : n ≤ j := le_trans hmn hjm1.1
    have hjc : (j : ℝ) ≤ (γ + 2) * n := by
      have : (j : ℝ) ≤ m + 1 := by exact_mod_cast hjm1.2
      nlinarith
    refine (h4 n hn4 hn3 s j h1 hjc h2).trans ?_
    have hA1 : totalHop n C s (j - 1) / (n : ℝ≥0∞) ≤ ENNReal.ofReal (B * (L + Λ)) := by
      have := hA (j - 1) (by omega) (by omega) (le_trans (Nat.sub_le j 1) h2)
      calc totalHop n C s (j - 1) / (n : ℝ≥0∞)
          ≤ ENNReal.ofReal (B * n * (L + Λ)) / ENNReal.ofReal n := by
            rw [ENNReal.ofReal_natCast]; exact ENNReal.div_le_div_right this _
        _ = ENNReal.ofReal (B * n * (L + Λ) / n) := (ENNReal.ofReal_div_of_pos hnpos).symm
        _ = ENNReal.ofReal (B * (L + Λ)) := by congr 1; field_simp
    have hA2 : ENNReal.ofReal (L / j) * totalHop n C s j ≤ ENNReal.ofReal (B * L * (L + Λ)) := by
      have hjpos : (0 : ℝ) < j := by
        have : (n : ℝ) ≤ j := by exact_mod_cast hjn
        linarith
      calc ENNReal.ofReal (L / j) * totalHop n C s j
          ≤ ENNReal.ofReal (L / j) * ENNReal.ofReal (B * n * (L + Λ)) :=
            mul_le_mul_right (hA j (by omega) hjm1.2 h2) _
        _ = ENNReal.ofReal (L / j * (B * n * (L + Λ))) :=
            (ENNReal.ofReal_mul (div_nonneg (by linarith) hjpos.le)).symm
        _ ≤ ENNReal.ofReal (B * L * (L + Λ)) := by
            apply ENNReal.ofReal_le_ofReal
            have : (n : ℝ) / j ≤ 1 := by
              rw [div_le_one hjpos]; exact_mod_cast hjn
            have e : L / j * (B * n * (L + Λ)) = (B * L * (L + Λ)) * (n / j) := by
              field_simp
            rw [e]
            have : 0 ≤ B * L * (L + Λ) := by
              have : 0 ≤ L := by linarith
              positivity
            nlinarith
    calc ENNReal.ofReal K4 * (1 + totalHop n C s (j - 1) / (n : ℝ≥0∞) +
          ENNReal.ofReal (Real.log n / j) * totalHop n C s j)
        ≤ ENNReal.ofReal K4 * (ENNReal.ofReal 1 + ENNReal.ofReal (B * (L + Λ)) +
            ENNReal.ofReal (B * L * (L + Λ))) := by
          rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal (K4 * (1 + B * (L + Λ) + B * L * (L + Λ))) := by
          have : 0 ≤ L := by linarith
          rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK4.le]
      _ ≤ ENNReal.ofReal (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [show K4 * (1 + 2 * B) * (L ^ 2 + Λ * L) = K4 * ((1 + 2 * B) * (L ^ 2 + Λ * L)) by ring]
          exact mul_le_mul_of_nonneg_left (ineq1 B L Λ hB0 hL1 hΛ0) hK4.le
  have hsum : ∑ j ∈ Jset n m, costFunctional n C s j ≤
      ENNReal.ofReal (2 * (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L))) := by
    calc ∑ j ∈ Jset n m, costFunctional n C s j
        ≤ ∑ j ∈ Jset n m, ENNReal.ofReal (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)) :=
          Finset.sum_le_sum hCj
      _ = (Jset n m).card * ENNReal.ofReal (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ENNReal.ofReal (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)) := by
          gcongr
          have : (Jset n m).card ≤ 2 :=
            le_trans (Finset.card_filter_le _ _) (Finset.card_le_two)
          exact_mod_cast this
      _ = _ := by rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
  have hL2 : 1 ≤ L ^ 2 + Λ * L := by nlinarith [mul_nonneg hΛ0 (by linarith : (0:ℝ) ≤ L)]
  refine h3'.trans ?_
  calc ENNReal.ofReal K3 * (1 + ∑ j ∈ Jset n m, costFunctional n C s j)
      ≤ ENNReal.ofReal K3 * (ENNReal.ofReal 1 +
          ENNReal.ofReal (2 * (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)))) := by
        rw [ENNReal.ofReal_one]; gcongr
    _ = ENNReal.ofReal (K3 * (1 + 2 * (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L)))) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_mul hK3.le]
    _ ≤ ENNReal.ofReal (K3 * (1 + 2 * (K4 * (1 + 2 * B))) * (L ^ 2 + Λ * L)) := by
        apply ENNReal.ofReal_le_ofReal
        have hX : 1 ≤ L ^ 2 + Λ * L := hL2
        have hc : 0 ≤ K4 * (1 + 2 * B) := by positivity
        have e : K3 * (1 + 2 * (K4 * (1 + 2 * B))) * (L ^ 2 + Λ * L) =
            K3 * ((L ^ 2 + Λ * L) + 2 * (K4 * (1 + 2 * B) * (L ^ 2 + Λ * L))) := by ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hK3.le
        linarith
