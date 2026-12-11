-- Prove2me | solution 1 for family353_positive_stationary_point_threshold
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T15:13:30.545531+00:00
-- url     : https://prove2.me/submissions/6c3e235b-952a-4059-9d12-9cc1a85c09af

import Mathlib

set_option autoImplicit false

namespace Family353

def Stationary (m A B D : ℝ) : Prop :=
  let k := m + 2
  let γ := (m + 3) / k
  A * (1 + B - A) = 0 ∧
    B * (m + A + γ * B * D - m * B) = 0 ∧
    (k - D) * A - (m - 1) * D + B * D * (1 + (1 - γ) * D) = 0

noncomputable def slope (m b : ℝ) : ℝ := ((m - 1) * b - (m + 1)) * (m + 2) / ((m + 3) * b)

noncomputable def polynomial (m b : ℝ) : ℝ :=
  8 * b ^ 2 - (m ^ 2 - 2 * m - 7) * b + m ^ 2 + 2 * m - 1

theorem third_component (m b : ℝ) (hm : 1 ≤ m) (hb : 0 < b) :
    let d := slope m b
    let γ := (m + 3) / (m + 2)
    (m + 2 - d) * (1 + b) - (m - 1) * d + b * d * (1 + (1 - γ) * d) =
      (m + 1) * (m + 2) * polynomial m b / ((m + 3) ^ 2 * b) := by
  have hk : m + 2 ≠ 0 := by linarith
  have hg : m + 3 ≠ 0 := by linarith
  dsimp [slope, polynomial]
  field_simp [hk, hg, hb.ne']
  ring

theorem eliminates (m a b d : ℝ) (hm : 1 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    Stationary m a b d ↔ a = 1 + b ∧ d = slope m b ∧ polynomial m b = 0 := by
  have hk : m + 2 ≠ 0 := by linarith
  have hg : m + 3 ≠ 0 := by linarith
  have hsecond (d : ℝ) :
      m + (1 + b) + (m + 3) / (m + 2) * b * d - m * b = 0 ↔ d = slope m b := by
    unfold slope
    constructor
    · intro h
      apply (eq_div_iff (mul_ne_zero hg hb.ne')).2
      field_simp [hk] at h
      linear_combination h
    · intro h
      rw [h]
      field_simp [hk, hg, hb.ne']
      ring
  constructor
  · unfold Stationary
    rintro ⟨ha', hb', hd'⟩
    have haeq : a = 1 + b := by linarith [(mul_eq_zero.mp ha').resolve_left ha.ne']
    subst a
    have hdeq := (hsecond d).1 ((mul_eq_zero.mp hb').resolve_left hb.ne')
    subst d
    refine ⟨rfl, rfl, ?_⟩
    have hz := third_component m b hm hb
    dsimp only at hz hd'
    rw [hd'] at hz
    have hcoef : (m + 1) * (m + 2) ≠ 0 := mul_ne_zero (by linarith) hk
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right
      (mul_ne_zero (pow_ne_zero _ hg) hb.ne'))).resolve_left hcoef
  · rintro ⟨rfl, rfl, hp⟩
    unfold Stationary
    dsimp only
    refine ⟨by ring, ?_, ?_⟩
    · rw [(hsecond _).2 rfl, mul_zero]
    · simpa only [hp, mul_zero, zero_div] using third_component m b hm hb

theorem complete_square (m b : ℝ) :
    (16 * b - (m ^ 2 - 2 * m - 7)) ^ 2 =
      32 * polynomial m b + (m - 9) * (m - 1) * (m + 3) ^ 2 := by
  unfold polynomial
  ring

theorem positive_stationary_iff (m : ℝ) (hm : 1 ≤ m) :
    (∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ Stationary m a b d) ↔ 9 ≤ m := by
  constructor
  · rintro ⟨a, b, d, ha, hb, hd, h⟩
    obtain ⟨_, hD, hq⟩ := (eliminates m a b d hm ha hb).1 h
    have hm1 : 1 < m := by
      rcases hm.eq_or_lt with rfl | hlt
      · rw [hD] at hd
        norm_num [slope] at hd
        exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hd).elim
      · exact hlt
    by_contra! hm9
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hm9) (sub_pos.mpr hm1))
      (sq_pos_of_pos (show 0 < m + 3 by linarith))
    have hs := complete_square m b
    rw [hq, mul_zero, zero_add] at hs
    linarith [sq_nonneg (16 * b - (m ^ 2 - 2 * m - 7))]
  · intro hm9
    let Δ := (m - 9) * (m - 1) * (m + 3) ^ 2
    let s := Real.sqrt Δ
    let b := (m ^ 2 - 2 * m - 7 + s) / 16
    have hΔ : 0 ≤ Δ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ
    have hb7 : (7 : ℝ) / 2 ≤ b := by
      dsimp only [b]
      nlinarith only [hs, mul_nonneg (show 0 ≤ m - 9 by linarith) (show 0 ≤ m + 7 by linarith)]
    have hb : 0 < b := by linarith
    have ha : 0 < 1 + b := by linarith
    have hd : 0 < slope m b := by
      unfold slope
      have hprod := mul_le_mul_of_nonneg_left hb7 (show 0 ≤ m - 1 by linarith)
      apply div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hb)
    have hsqEq : 16 * b - (m ^ 2 - 2 * m - 7) = s := by dsimp only [b]; ring
    have hp : polynomial m b = 0 := by
      have hh := complete_square m b
      rw [hsqEq, hs2] at hh
      change Δ = 32 * polynomial m b + Δ at hh
      linarith
    exact ⟨1 + b, b, slope m b, ha, hb, hd, (eliminates m _ b _ hm ha hb).2 ⟨rfl, rfl, hp⟩⟩

theorem dimension_nine_unique (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Stationary 9 a b d ↔ a = 9 / 2 ∧ b = 7 / 2 ∧ d = 33 / 7 := by
  rw [eliminates 9 a b d (by norm_num) ha hb]
  constructor
  · rintro ⟨hA, hD, hq⟩
    have h0 : (b - 7 / 2) ^ 2 = 0 := by
      unfold polynomial at hq
      nlinarith only [hq]
    have hB : b = 7 / 2 := by
      rw [pow_two] at h0
      rcases mul_eq_zero.mp h0 with hz | hz <;> linarith
    subst b
    norm_num [slope] at hA hD ⊢
    exact ⟨hA, hD⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [slope, polynomial]

end Family353

theorem solution :
    let stationary := fun (m A B D : ℝ) =>
      let k := m + 2
      let γ := (m + 3) / k
      A * (1 + B - A) = 0 ∧
        B * (m + A + γ * B * D - m * B) = 0 ∧
        (k - D) * A - (m - 1) * D + B * D * (1 + (1 - γ) * D) = 0
    (∀ m : ℝ, 1 ≤ m →
      ((∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ stationary m A B D) ↔ 9 ≤ m)) ∧
    (∀ A B D : ℝ, 0 < A → 0 < B →
      (stationary 9 A B D ↔ A = 9 / 2 ∧ B = 7 / 2 ∧ D = 33 / 7)) := by
  exact ⟨Family353.positive_stationary_iff, Family353.dimension_nine_unique⟩
