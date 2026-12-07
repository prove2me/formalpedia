-- Prove2me | solution 1 for PopRAM.fact_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:33:25.028529+00:00
-- url     : https://prove2.me/submissions/f8fe6fd7-3026-4c89-b8cd-d69acff99191

import Mathlib
import Definitions.hex_d2.hex_db.Def_PopRAM_PProgram


open PopRAM

lemma popram_fact2_lower (P : PProgram) (C : ℕ) (hC : 2 ≤ C) (w : ℕ) :
    2 * 2 ^ w ≤ P.nPop C w := by
  unfold PProgram.nPop
  have : 2 ^ w ≤ (P.TR w + P.TP w + 1) * 2 ^ w + P.rho' w * w :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)
  calc 2 * 2 ^ w ≤ C * ((P.TR w + P.TP w + 1) * 2 ^ w + P.rho' w * w) := Nat.mul_le_mul hC this

lemma popram_fact2_upper (P : PProgram) (C : ℕ) :
    ∃ M c : ℕ, 1 ≤ M ∧ ∀ w, P.nPop C w ≤ C * M * (w + 1) ^ c * 2 ^ w := by
  obtain ⟨c, hc⟩ := P.poly
  obtain ⟨d, hd⟩ := P.rho_le
  refine ⟨d * c + 2 * c + 5, c, by omega, fun w => ?_⟩
  have h1 := hc w
  have h2 := hd w
  have hp : 1 ≤ (w + 1) ^ c := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hw : w ≤ 2 ^ w := (Nat.lt_two_pow_self).le
  have hr : P.rho w ≤ d * (c * (w + 1) ^ c) := le_trans h2 (Nat.mul_le_mul_left _ h1)
  have hsum : P.TR w + P.TP w + 1 + P.rho' w ≤ (d * c + 2 * c + 5) * (w + 1) ^ c := by
    unfold PProgram.rho'
    have : P.TR w + P.TP w ≤ c * (w + 1) ^ c := by omega
    have e : (d * c + 2 * c + 5) * (w + 1) ^ c
        = d * (c * (w + 1) ^ c) + 2 * (c * (w + 1) ^ c) + 5 * (w + 1) ^ c := by ring
    rw [e]; linarith
  unfold PProgram.nPop
  have : (P.TR w + P.TP w + 1) * 2 ^ w + P.rho' w * w
      ≤ (P.TR w + P.TP w + 1 + P.rho' w) * 2 ^ w := by
    have := Nat.mul_le_mul_left (P.rho' w) hw
    nlinarith
  calc C * ((P.TR w + P.TP w + 1) * 2 ^ w + P.rho' w * w)
      ≤ C * ((P.TR w + P.TP w + 1 + P.rho' w) * 2 ^ w) := Nat.mul_le_mul_left _ this
    _ ≤ C * ((d * c + 2 * c + 5) * (w + 1) ^ c * 2 ^ w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum)
    _ = C * (d * c + 2 * c + 5) * (w + 1) ^ c * 2 ^ w := by ring

lemma popram_fact2_eventually (A c : ℕ) : ∃ w₀ : ℕ, ∀ w ≥ w₀, A * (w + 1) ^ c < 2 ^ w := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one c
    (r := (1 / 2 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hpos : (0 : ℝ) < 1 / ((A : ℝ) * 2 ^ c + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max N 1, fun w hw => ?_⟩
  have h := hN w (le_of_max_le_left hw)
  have hw1 : 1 ≤ w := le_of_max_le_right hw
  have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h2w : (0 : ℝ) < 2 ^ w := by positivity
  have hhalf : ((1 / 2 : ℝ)) ^ w = 1 / 2 ^ w := by rw [div_pow, one_pow]
  rw [hhalf] at h
  have key : (w : ℝ) ^ c * (A * 2 ^ c + 1) < 2 ^ w := by
    rw [mul_one_div, div_lt_div_iff₀ h2w (by positivity), one_mul] at h
    linarith
  have hle : ((w : ℝ) + 1) ^ c ≤ 2 ^ c * (w : ℝ) ^ c := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have : (A : ℝ) * ((w : ℝ) + 1) ^ c < 2 ^ w := by
    have hA : (0 : ℝ) ≤ A := by positivity
    have hwc : (0 : ℝ) ≤ (w : ℝ) ^ c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle hA]
  exact_mod_cast this

theorem solution (P : PopRAM.PProgram) (C : ℕ) (hC : 2 ≤ C) :
    (∃ K : ℝ, ∀ w : ℕ, 1 ≤ w →
      (w : ℝ) ≤ Real.logb 2 (P.nPop C w) ∧
      Real.logb 2 (P.nPop C w) ≤ w + K * Real.logb 2 (w + 1)) ∧
    ∃ w₀ : ℕ, ∀ w ≥ w₀, Real.logb 2 (P.nPop C w) < 2 * w := by
  obtain ⟨M, c, hM, hup⟩ := popram_fact2_upper P C
  have hlow := popram_fact2_lower P C hC
  have npos : ∀ w, (0 : ℝ) < P.nPop C w := fun w => by
    have : 0 < P.nPop C w := lt_of_lt_of_le (by positivity) (hlow w)
    exact_mod_cast this
  have hupR : ∀ w, (P.nPop C w : ℝ) ≤ ((C * M : ℕ) : ℝ) * ((w : ℝ) + 1) ^ c * 2 ^ w := by
    intro w; have := hup w; push_cast at this ⊢; exact_mod_cast this
  have hCM : (1 : ℝ) ≤ ((C * M : ℕ) : ℝ) := by
    have : 1 ≤ C * M := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  refine ⟨⟨Real.logb 2 ((C * M : ℕ) : ℝ) + c, fun w hw => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Real.le_logb_iff_rpow_le (by norm_num) (npos w), Real.rpow_natCast]
    have := hlow w
    have : (2 : ℝ) ^ w ≤ P.nPop C w := by exact_mod_cast (by omega : 2 ^ w ≤ P.nPop C w)
    exact this
  · have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hl1 : (1 : ℝ) ≤ Real.logb 2 ((w : ℝ) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; linarith
    have hL0 : 0 ≤ Real.logb 2 ((C * M : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) hCM
    calc Real.logb 2 (P.nPop C w)
        ≤ Real.logb 2 (((C * M : ℕ) : ℝ) * ((w : ℝ) + 1) ^ c * 2 ^ w) :=
          Real.logb_le_logb_of_le (by norm_num) (npos w) (hupR w)
      _ = Real.logb 2 ((C * M : ℕ) : ℝ) + c * Real.logb 2 ((w : ℝ) + 1) + w := by
          rw [Real.logb_mul (mul_pos (by linarith) (by positivity)).ne' (by positivity),
            Real.logb_mul (by linarith) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ w + (Real.logb 2 ((C * M : ℕ) : ℝ) + c) * Real.logb 2 ((w : ℝ) + 1) := by
          nlinarith
  · obtain ⟨w₀, hw₀⟩ := popram_fact2_eventually (C * M) c
    refine ⟨w₀, fun w hw => ?_⟩
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (npos w)]
    have h := hw₀ w hw
    have hR : ((C * M : ℕ) : ℝ) * ((w : ℝ) + 1) ^ c < 2 ^ w := by exact_mod_cast h
    have h2 : (0 : ℝ) < 2 ^ w := by positivity
    calc (P.nPop C w : ℝ) ≤ ((C * M : ℕ) : ℝ) * ((w : ℝ) + 1) ^ c * 2 ^ w := hupR w
      _ < 2 ^ w * 2 ^ w := by nlinarith
      _ = (2 : ℝ) ^ ((2 * w : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, ← pow_add]; ring_nf
      _ = (2 : ℝ) ^ (2 * (w : ℝ)) := by push_cast; ring_nf
