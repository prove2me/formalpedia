-- Prove2me | solution 1 for LearnCollude.harmonic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:47:34.535064+00:00
-- url     : https://prove2.me/submissions/9c81b4ea-7ba7-4814-bf80-7c8b59d1e00d

import Mathlib
import Definitions.hex_5c.hex_2e.Def_LearnCollude_harmonic

lemma lc_shift (x p : ℝ) (hx : 0 < x) (h : ℝ) (hh : -x ≤ h) :
    x ^ p * (1 + h / x) ^ p = (x + h) ^ p := by
  have h1 : 0 ≤ 1 + h / x := by
    rw [← div_self hx.ne', ← add_div]; exact div_nonneg (by linarith) hx.le
  rw [← Real.mul_rpow hx.le h1]
  congr 1; field_simp

lemma lc_termA (x p : ℝ) (hx : 1 ≤ x) (hp0 : 0 < p) (hp1 : p < 1) :
    (x - 1) ^ p < x ^ p - p * x ^ (p - 1) := by
  have hx0 : 0 < x := by linarith
  have hs : -1 ≤ -1 / x := by
    rw [le_div_iff₀ hx0]; linarith
  have hs' : -1 / x ≠ 0 := div_ne_zero (by norm_num) hx0.ne'
  have key := rpow_one_add_lt_one_add_mul_self hs hs' hp0 hp1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have := mul_lt_mul_of_pos_left key hxp
  have e := lc_shift x p hx0 (-1) (by linarith)
  rw [Real.rpow_sub_one hx0.ne']
  have e2 : x ^ p * (1 + -1 / x) ^ p = (x - 1) ^ p := by
    rw [show x - 1 = x + -1 by ring]; exact e
  rw [← e2]
  calc x ^ p * (1 + -1 / x) ^ p < x ^ p * (1 + p * (-1 / x)) := this
    _ = x ^ p - p * (x ^ p / x) := by ring

lemma lc_termB (x p : ℝ) (hx : 1 ≤ x) (hp : 1 ≤ p) :
    x ^ p - p * x ^ (p - 1) ≤ (x - 1) ^ p := by
  have hx0 : 0 < x := by linarith
  have hs : -1 ≤ -1 / x := by
    rw [le_div_iff₀ hx0]; linarith
  have key := one_add_mul_self_le_rpow_one_add hs hp
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have := mul_le_mul_of_nonneg_left key hxp.le
  have e := lc_shift x p hx0 (-1) (by linarith)
  rw [Real.rpow_sub_one hx0.ne']
  have e2 : x ^ p * (1 + -1 / x) ^ p = (x - 1) ^ p := by
    rw [show x - 1 = x + -1 by ring]; exact e
  rw [← e2]
  calc x ^ p - p * (x ^ p / x) = x ^ p * (1 + p * (-1 / x)) := by ring
    _ ≤ _ := this

lemma lc_termC (x p : ℝ) (hx : 0 < x) (hp : 1 ≤ p) :
    x ^ p + p * x ^ (p - 1) ≤ (x + 1) ^ p := by
  have hs : -1 ≤ 1 / x := by
    have : 0 < 1 / x := by positivity
    linarith
  have key := one_add_mul_self_le_rpow_one_add hs hp
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have := mul_le_mul_of_nonneg_left key hxp.le
  have e := lc_shift x p hx 1 (by linarith)
  rw [Real.rpow_sub_one hx.ne', ← e]
  calc x ^ p + p * (x ^ p / x) = x ^ p * (1 + p * (1 / x)) := by ring
    _ ≤ _ := this

lemma lc_succ (t : ℕ) (r : ℝ) : LearnCollude.harmonic (t + 1) r = LearnCollude.harmonic t r + ((t : ℝ) + 1) ^ (-r) := by
  unfold LearnCollude.harmonic
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

lemma lc_one (r : ℝ) : LearnCollude.harmonic 1 r = 1 := by
  simp [LearnCollude.harmonic]

theorem solution :
    (∀ r : ℝ, 0 < r → r < 1 → ∀ t : ℕ, 1 ≤ t →
      LearnCollude.harmonic t r ≤ 1 + ((t : ℝ) ^ (1 - r) - 1) / (1 - r) ∧
      (2 ≤ t → LearnCollude.harmonic t r < 1 + ((t : ℝ) ^ (1 - r) - 1) / (1 - r))) ∧
    (∀ α : ℝ, 0 < α → ∀ c : ℕ, 1 ≤ c →
      1 + ((c : ℝ) ^ (1 + α) - 1) / (1 + α) ≤ LearnCollude.harmonic c (-α) ∧
      LearnCollude.harmonic c (-α) ≤ (((c : ℝ) + 1) ^ (1 + α) - 1) / (1 + α)) := by
  refine ⟨fun r hr0 hr1 => ?_, fun α hα => ?_⟩
  · have hp : 0 < 1 - r := by linarith
    -- step: (s+1)^(-r) < F(s+1) - F(s)
    have step : ∀ s : ℕ, ((s : ℝ) + 1) ^ (-r) <
        (((s : ℝ) + 1) ^ (1 - r) - (s : ℝ) ^ (1 - r)) / (1 - r) := by
      intro s
      have h := lc_termA ((s : ℝ) + 1) (1 - r) (by have := s.cast_nonneg (α := ℝ); linarith) hp
        (by linarith)
      rw [lt_div_iff₀ hp]
      have : (1 - r - 1) = -r := by ring
      rw [this] at h
      simp only [add_sub_cancel_right] at h
      linarith
    have le : ∀ t : ℕ, 1 ≤ t → LearnCollude.harmonic t r ≤ 1 + ((t : ℝ) ^ (1 - r) - 1) / (1 - r) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simp [lc_one]
      | succ s hs ih =>
        rw [lc_succ]
        have := step s
        have e : 1 + (((s + 1 : ℕ) : ℝ) ^ (1 - r) - 1) / (1 - r) =
            1 + ((s : ℝ) ^ (1 - r) - 1) / (1 - r) +
              (((s : ℝ) + 1) ^ (1 - r) - (s : ℝ) ^ (1 - r)) / (1 - r) := by
          push_cast; field_simp; ring
        rw [e]; linarith
    intro t ht
    refine ⟨le t ht, fun h2 => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [lc_succ]
    have := step s
    have ih := le s (by omega)
    have e : 1 + (((s + 1 : ℕ) : ℝ) ^ (1 - r) - 1) / (1 - r) =
        1 + ((s : ℝ) ^ (1 - r) - 1) / (1 - r) +
          (((s : ℝ) + 1) ^ (1 - r) - (s : ℝ) ^ (1 - r)) / (1 - r) := by
      push_cast; field_simp; ring
    rw [e]; linarith
  · have hp : 0 < 1 + α := by linarith
    have hp1 : 1 ≤ 1 + α := by linarith
    have hneg : ∀ x : ℝ, x ^ (-(-α)) = x ^ α := fun x => by rw [neg_neg]
    have hpm : (1 + α - 1) = α := by ring
    -- lower step: F(s+1) - F(s) ≤ (s+1)^α
    have stepL : ∀ s : ℕ, (((s : ℝ) + 1) ^ (1 + α) - (s : ℝ) ^ (1 + α)) / (1 + α) ≤
        ((s : ℝ) + 1) ^ α := by
      intro s
      have h := lc_termB ((s : ℝ) + 1) (1 + α) (by have := s.cast_nonneg (α := ℝ); linarith) hp1
      rw [hpm] at h
      simp only [add_sub_cancel_right] at h
      rw [div_le_iff₀ hp]; linarith
    -- upper step: (s+1)^α ≤ G(s+1) - G(s)
    have stepU : ∀ s : ℕ, ((s : ℝ) + 1) ^ α ≤
        (((s : ℝ) + 1 + 1) ^ (1 + α) - ((s : ℝ) + 1) ^ (1 + α)) / (1 + α) := by
      intro s
      have h := lc_termC ((s : ℝ) + 1) (1 + α) (by positivity) hp1
      rw [hpm] at h
      rw [le_div_iff₀ hp]; linarith
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      rw [lc_one]
      constructor
      · simp
      · norm_num
        rw [le_div_iff₀ hp]
        have := lc_termC 1 (1 + α) one_pos hp1
        simp at this
        norm_num at this ⊢
        linarith
    | succ s hs ih =>
      rw [lc_succ, hneg]
      obtain ⟨ihL, ihU⟩ := ih
      constructor
      · have := stepL s
        have e : 1 + (((s + 1 : ℕ) : ℝ) ^ (1 + α) - 1) / (1 + α) =
            1 + ((s : ℝ) ^ (1 + α) - 1) / (1 + α) +
              (((s : ℝ) + 1) ^ (1 + α) - (s : ℝ) ^ (1 + α)) / (1 + α) := by
          push_cast; field_simp; ring
        rw [e]; linarith
      · have := stepU s
        have e : ((((s + 1 : ℕ) : ℝ) + 1) ^ (1 + α) - 1) / (1 + α) =
            (((s : ℝ) + 1) ^ (1 + α) - 1) / (1 + α) +
              (((s : ℝ) + 1 + 1) ^ (1 + α) - ((s : ℝ) + 1) ^ (1 + α)) / (1 + α) := by
          push_cast; field_simp; ring
        rw [e]; linarith
