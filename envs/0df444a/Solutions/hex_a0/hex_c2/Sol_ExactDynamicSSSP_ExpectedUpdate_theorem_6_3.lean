-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:39:33.131621+00:00
-- url     : https://prove2.me/submissions/74bb6f6a-1848-457f-9a7c-ddc483cf261f

import Mathlib
import Theorems.hex_18.hex_f6.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_3
import Theorems.hex_96.hex_28.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_4
import Theorems.hex_35.hex_47.Thm_ExactDynamicSSSP_ExpectedUpdate_subcritical_totalHop
import Theorems.hex_43.hex_e0.Thm_ExactDynamicSSSP_ExpectedUpdate_window_totalHop

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.Glue63

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this

theorem log_le_self' {n : ℕ} (hn : 3 ≤ n) : Real.log n ≤ n := by
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact (Real.log_le_sub_one_of_pos this).trans (by linarith)

/-- Bound on `A_i` across the subcritical and window ranges. -/
theorem hA {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 ≤ a) {Kw : ℝ} (hKw : 0 < Kw) {nw : ℕ}
    (hw : ∀ n : ℕ, nw ≤ n → ∀ (s : Fin n) (j : ℕ),
      3 * (n : ℝ) / 4 ≤ j → (j : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        totalHop n C s j ≤ ENNReal.ofReal (Kw * n / Real.log n))
    {n : ℕ} (hn : nw ≤ n) (hn3 : 3 ≤ n) (s : Fin n) (i : ℕ)
    (hi : (i : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) (hiN : i ≤ numPairs n) :
    totalHop n C s i ≤ ENNReal.ofReal (Kw * n / Real.log n + 12) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := one_le_log hn3
  have hK0 : 0 ≤ Kw * n / Real.log n := by positivity
  by_cases h4 : 4 * i ≤ 3 * n
  · refine (subcritical_totalHop C hC s i h4).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (4 : ℝ) * i ≤ 3 * n := by exact_mod_cast h4
    have : 16 * (i : ℝ) / n ≤ 12 := by rw [div_le_iff₀ hnpos]; linarith
    linarith
  · have : 3 * (n : ℝ) / 4 ≤ i := by
      have : (3 : ℝ) * n ≤ 4 * i := by exact_mod_cast (by omega : 3 * n ≤ 4 * i)
      linarith
    exact (hw n hn s i this hi hiN).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem hB {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 ≤ a) {Kw : ℝ} (hKw : 0 < Kw) {nw : ℕ}
    (hw : ∀ n : ℕ, nw ≤ n → ∀ (s : Fin n) (j : ℕ),
      3 * (n : ℝ) / 4 ≤ j → (j : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        totalHop n C s j ≤ ENNReal.ofReal (Kw * n / Real.log n))
    {n : ℕ} (hn : nw ≤ n) (hn3 : 3 ≤ n) (s : Fin n) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : (j : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3)) (hjN : j ≤ numPairs n) :
    ENNReal.ofReal (Real.log n / j) * totalHop n C s j ≤ ENNReal.ofReal (2 * Kw + 16) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hl := one_le_log hn3
  have hl0 : 0 ≤ Real.log n := by linarith
  by_cases h4 : 4 * j ≤ 3 * n
  · calc ENNReal.ofReal (Real.log n / j) * totalHop n C s j
        ≤ ENNReal.ofReal (Real.log n / j) * ENNReal.ofReal (16 * (j : ℝ) / n) :=
          mul_le_mul_right (subcritical_totalHop C hC s j h4) _
      _ = ENNReal.ofReal (Real.log n / j * (16 * (j : ℝ) / n)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Kw + 16) := by
          apply ENNReal.ofReal_le_ofReal
          have e : Real.log n / j * (16 * (j : ℝ) / n) = 16 * (Real.log n / n) := by
            field_simp
          rw [e]
          have : Real.log n / n ≤ 1 := by rw [div_le_one hnpos]; exact log_le_self' hn3
          nlinarith
  · have h34 : 3 * (n : ℝ) / 4 ≤ j := by
      have : (3 : ℝ) * n ≤ 4 * j := by exact_mod_cast (by omega : 3 * n ≤ 4 * j)
      linarith
    calc ENNReal.ofReal (Real.log n / j) * totalHop n C s j
        ≤ ENNReal.ofReal (Real.log n / j) * ENNReal.ofReal (Kw * n / Real.log n) :=
          mul_le_mul_right (hw n hn s j h34 hj hjN) _
      _ = ENNReal.ofReal (Real.log n / j * (Kw * n / Real.log n)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 * Kw + 16) := by
          apply ENNReal.ofReal_le_ofReal
          have e : Real.log n / j * (Kw * n / Real.log n) = Kw * (n / j) := by
            field_simp
          rw [e]
          have : (n : ℝ) / j ≤ 2 := by rw [div_le_iff₀ hjpos]; linarith
          nlinarith

end ExactDynamicSSSP.ExpectedUpdate.Glue63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.Glue63 in
theorem solution (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        (edgeCount m₀ ops t : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) →
          expectedWork n C s m₀ ops t ≤ ENNReal.ofReal K := by
  obtain ⟨K3, hK3, n3, h3⟩ := lemma_6_3 C hC
  obtain ⟨K4, hK4, n4, h4⟩ := (lemma_6_4 C hC).2 (a + 3) (by linarith)
  obtain ⟨Kw, hKw, nw, hw⟩ := window_totalHop C hC (a + 1) (by linarith)
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = K4 * (1 + (Kw + 12) + (2 * Kw + 16)) := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  refine ⟨K3 * (1 + 2 * Cc), by positivity, max (max n3 n4) nw, ?_⟩
  intro n hn hn3 s m₀ ops t hv hm
  have hn3' : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn4 : n4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnw : nw ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := one_le_log hn3
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hpown : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ n := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      _ = n := Real.rpow_one _
  -- every required index is in range
  have hrange : ∀ j ∈ Jset n (edgeCount m₀ ops t),
      1 ≤ j ∧ j ≤ numPairs n ∧ (j : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro j hj
    simp only [Jset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj
    obtain ⟨hj, h1, h2⟩ := hj
    refine ⟨h1, h2, ?_⟩
    have : (j : ℝ) ≤ edgeCount m₀ ops t + 1 := by
      rcases hj with rfl | rfl
      · linarith
      · push_cast; linarith
    nlinarith
  have hCj : ∀ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j ≤ ENNReal.ofReal Cc := by
    intro j hj
    obtain ⟨h1, h2, h3'⟩ := hrange j hj
    have hjc : (j : ℝ) ≤ (a + 3) * n := by nlinarith
    refine (h4 n hn4 hn3 s j h1 hjc h2).trans ?_
    -- the two terms
    have hA1 : totalHop n C s (j - 1) / (n : ℝ≥0∞) ≤ ENNReal.ofReal (Kw + 12) := by
      have hi : ((j - 1 : ℕ) : ℝ) ≤ n + (a + 1) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
        le_trans (by exact_mod_cast Nat.sub_le j 1) h3'
      have hA' := hA hC ha hKw hw hnw hn3 s (j - 1) hi (le_trans (Nat.sub_le j 1) h2)
      calc totalHop n C s (j - 1) / (n : ℝ≥0∞)
          ≤ ENNReal.ofReal (Kw * n / Real.log n + 12) / ENNReal.ofReal n := by
            rw [ENNReal.ofReal_natCast]; exact ENNReal.div_le_div_right hA' _
        _ = ENNReal.ofReal ((Kw * n / Real.log n + 12) / n) :=
            (ENNReal.ofReal_div_of_pos hnpos).symm
        _ ≤ ENNReal.ofReal (Kw + 12) := by
            apply ENNReal.ofReal_le_ofReal
            have e : (Kw * n / Real.log n + 12) / n = Kw / Real.log n + 12 / n := by
              field_simp
            rw [e]
            have : Kw / Real.log n ≤ Kw := div_le_self hKw.le hl
            have : 12 / (n : ℝ) ≤ 12 := div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
            linarith
    have hB1 := hB hC ha hKw hw hnw hn3 s j h1 h3' h2
    calc ENNReal.ofReal K4 * (1 + totalHop n C s (j - 1) / (n : ℝ≥0∞) +
          ENNReal.ofReal (Real.log n / j) * totalHop n C s j)
        ≤ ENNReal.ofReal K4 * (ENNReal.ofReal 1 + ENNReal.ofReal (Kw + 12) +
            ENNReal.ofReal (2 * Kw + 16)) := by
          rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal Cc := by
          rw [hCc, ← ENNReal.ofReal_add (by norm_num) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK4.le]
  have hsum : ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j ≤ ENNReal.ofReal (2 * Cc) := by
    calc ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j
        ≤ ∑ j ∈ Jset n (edgeCount m₀ ops t), ENNReal.ofReal Cc := Finset.sum_le_sum hCj
      _ = (Jset n (edgeCount m₀ ops t)).card * ENNReal.ofReal Cc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ENNReal.ofReal Cc := by
          gcongr
          have : (Jset n (edgeCount m₀ ops t)).card ≤ 2 :=
            le_trans (Finset.card_filter_le _ _) (Finset.card_le_two)
          exact_mod_cast this
      _ = ENNReal.ofReal (2 * Cc) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine ((h3 n hn3' hn3 s m₀ ops t hv).1).trans ?_
  calc ENNReal.ofReal K3 * (1 + ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j)
      ≤ ENNReal.ofReal K3 * (ENNReal.ofReal 1 + ENNReal.ofReal (2 * Cc)) := by
        rw [ENNReal.ofReal_one]; gcongr
    _ = ENNReal.ofReal (K3 * (1 + 2 * Cc)) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_mul hK3.le]
