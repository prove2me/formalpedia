-- Prove2me | solution 1 for NearlyOptimalListLabeling.corollary4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-12T01:07:42.338183+00:00
-- url     : https://prove2.me/submissions/9009bf82-575d-40b4-bcff-48a13565b878
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8f.hex_24.Thm_NearlyOptimalListLabeling_corollary27
import Theorems.hex_be.hex_4c.Thm_NearlyOptimalListLabeling_halfArrayFromSeeSaw
import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

open NearlyOptimalListLabeling

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, BatchBound n 0 n (C * fullRate n) := by
  -- `BatchBound` is monotone in its bound.
  have batchBound_mono : ∀ {m s ins : ℕ} {b1 b2 : ℝ}, b1 ≤ b2 →
      BatchBound m s ins b1 → BatchBound m s ins b2 := by
    intro m s ins b1 b2 hle hb
    obtain ⟨A, init, hA⟩ := hb
    refine ⟨A, init, fun n edits hins => le_trans (hA n edits hins) ?_⟩
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  -- Elementary facts about `logSize`, `logLog`, and `seeSawRate`.
  have hSge2 : ∀ n : ℕ, (2 : ℝ) ≤ logSize n := by
    intro n
    have hcast : (4 : ℝ) ≤ ((max n 4 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right n 4)
    have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 4 by norm_num) hcast
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [h4] at h
    exact h
  have hLge1 : ∀ n : ℕ, (1 : ℝ) ≤ logLog n := by
    intro n
    have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) (hSge2 n)
    have h2 : Real.logb 2 (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) by norm_num, Real.logb_pow]; simp
    rw [h2] at h
    exact h
  have hss1 : ∀ n : ℕ, (1 : ℝ) ≤ seeSawRate n := by
    intro n
    have hL3 : (1 : ℝ) ≤ (logLog n) ^ 3 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (hLge1 n) 3
      simpa using h
    show (1 : ℝ) ≤ logSize n * (logLog n) ^ 3
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ logSize n * (logLog n) ^ 3 :=
          mul_le_mul (by linarith [hSge2 n] : (1 : ℝ) ≤ logSize n) hL3 zero_le_one
            (by linarith [hSge2 n])
  have hssmono : Monotone seeSawRate := by
    intro a b hab
    have hSmono : logSize a ≤ logSize b := by
      have hcast : ((max a 4 : ℕ) : ℝ) ≤ ((max b 4 : ℕ) : ℝ) := by
        exact_mod_cast (max_le_max hab le_rfl)
      have hpos : (0 : ℝ) < ((max a 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < max a 4)
      exact Real.logb_le_logb_of_le (by norm_num) hpos hcast
    have hLmono : logLog a ≤ logLog b :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith [hSge2 a]) hSmono
    show logSize a * (logLog a) ^ 3 ≤ logSize b * (logLog b) ^ 3
    exact mul_le_mul hSmono
      (pow_le_pow_left₀ (by linarith [hLge1 a]) hLmono 3)
      (pow_nonneg (by linarith [hLge1 a]) 3) (by linarith [hSge2 b])
  -- The half-array bound, weakened to the truncated rate `max 1 (C₀·seeSawRate)`.
  obtain ⟨C0, hC0pos, hhalf0⟩ := halfArrayFromSeeSaw
  have ht'mono : Monotone (fun n => max 1 (C0 * seeSawRate n)) := by
    intro a b hab
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (hssmono hab) hC0pos.le)
  have ht'1 : ∀ n : ℕ, (1 : ℝ) ≤ max 1 (C0 * seeSawRate n) := fun n => le_max_left _ _
  have hhalf : HalfArrayBound (fun n => max 1 (C0 * seeSawRate n)) := by
    intro n hn
    exact batchBound_mono (le_max_right 1 (C0 * seeSawRate n)) (hhalf0 n hn)
  obtain ⟨C1, hC1pos, hcor⟩ := corollary27 _ ht'mono ht'1 hhalf
  refine ⟨C1 * max 1 C0, mul_pos hC1pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    1, fun n hn => ?_⟩
  refine batchBound_mono ?_ (hcor n hn)
  have hssnn : (0 : ℝ) ≤ seeSawRate n := le_trans zero_le_one (hss1 n)
  have hmaxle : max 1 (C0 * seeSawRate n) ≤ (max 1 C0) * seeSawRate n := by
    have hfirst : (1 : ℝ) ≤ (max 1 C0) * seeSawRate n := by
      calc (1 : ℝ) ≤ seeSawRate n := hss1 n
        _ = 1 * seeSawRate n := by ring
        _ ≤ (max 1 C0) * seeSawRate n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hssnn
    have hsecond : C0 * seeSawRate n ≤ (max 1 C0) * seeSawRate n :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hssnn
    exact max_le hfirst hsecond
  show C1 * (max 1 (C0 * seeSawRate n)) * logSize n
    ≤ (C1 * max 1 C0) * (logSize n * seeSawRate n)
  calc C1 * (max 1 (C0 * seeSawRate n)) * logSize n
      ≤ C1 * ((max 1 C0) * seeSawRate n) * logSize n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmaxle hC1pos.le) (by linarith [hSge2 n])
    _ = (C1 * max 1 C0) * (logSize n * seeSawRate n) := by ring
