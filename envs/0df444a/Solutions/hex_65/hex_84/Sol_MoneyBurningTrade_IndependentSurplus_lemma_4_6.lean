-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T15:01:46.957468+00:00
-- url     : https://prove2.me/submissions/f6fb84f0-7892-4de3-9d45-611042f36985

import Mathlib
import Definitions.hex_75.hex_e6.Def_MoneyBurningTrade_IndependentSurplus_SymmetricGrid

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    IsGrid (symmetricGrid k) ∧
    gridCondition (symmetricGrid k) (symmetricDelta k) := by
  set δ := symmetricDelta k with hδ
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by rw [hδ]; unfold symmetricDelta; push_cast; positivity
  have hδ1 : δ ≤ 1 / 400 := by
    rw [hδ]; unfold symmetricDelta; push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set q := (symmetricGrid k).q with hqdef
  have hn : (symmetricGrid k).n = 2 * k := rfl
  have v0 : q 0 = 0 := by simp [hqdef, symmetricGrid]
  have vL : ∀ i, 1 ≤ i → i < k → q i = 1 / 2 - δ ^ i := by
    intro i h1 h2; simp only [hqdef, symmetricGrid]
    rw [if_neg (by omega), if_pos h2]
  have vk : q k = 1 / 2 := by
    simp only [hqdef, symmetricGrid]; simp; omega
  have vR : ∀ i, k < i → i < 2 * k → q i = 1 / 2 + δ ^ (2 * k - i) := by
    intro i h1 h2; simp only [hqdef, symmetricGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]
  have vE : q (2 * k) = 1 := by
    simp only [hqdef, symmetricGrid]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have pp : ∀ a : ℕ, 0 < δ ^ a := fun a => pow_pos hδ0 a
  have pl : ∀ a : ℕ, δ ^ a ≤ 1 := fun a => pow_le_one₀ hδ0.le (by linarith)
  have ps : ∀ a : ℕ, δ ^ (a + 1) = δ ^ a * δ := fun a => pow_succ δ a
  -- steps
  have step : ∀ m, m < 2 * k → q m < q (m + 1) := by
    intro m hm
    rcases Nat.lt_or_ge m 1 with h | h
    · obtain rfl : m = 0 := by omega
      rw [v0, vL 1 le_rfl (by omega)]; simp; linarith
    rcases Nat.lt_or_ge (m + 1) k with h2 | h2
    · rw [vL m h (by omega), vL (m + 1) (by omega) h2, ps]
      nlinarith [pp m]
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · rw [vL m h (by omega), ← h3, vk]; linarith [pp m]
    rcases Nat.eq_or_lt_of_le (show k ≤ m by omega) with h4 | h4
    · subst h4; rw [vk, vR (k + 1) (by omega) (by omega)]; linarith [pp (2 * k - (k + 1))]
    rcases Nat.lt_or_ge (m + 1) (2 * k) with h5 | h5
    · rw [vR m h4 (by omega), vR (m + 1) (by omega) h5]
      have e : 2 * k - m = (2 * k - (m + 1)) + 1 := by omega
      rw [e, ps]; nlinarith [pp (2 * k - (m + 1))]
    · have e : m + 1 = 2 * k := by omega
      rw [e, vE, vR m h4 (by omega)]
      have e2 : 2 * k - m = 1 := by omega
      rw [e2]; simp; linarith
  have mono : ∀ i j, i < j → j ≤ 2 * k → q i < q j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i j with h | h
      · exact (ih h (by omega)).trans (step j (by omega))
      · obtain rfl : i = j := by omega
        exact step i (by omega)
  have monole : ∀ i j, i ≤ j → j ≤ 2 * k → q i ≤ q j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (mono i j h hj).le
  have P1 : ∀ i, 1 ≤ i → i ≤ k → 1 / 2 - q i ≤ 4 * δ * (1 / 2 - q (i - 1)) := by
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [vL 1 le_rfl (by omega)]; simp [v0]; linarith
    rcases Nat.eq_or_lt_of_le h2 with h' | h'
    · rw [h', vk, vL (k - 1) (by omega) (by omega)]; nlinarith [pp (k - 1)]
    · rw [vL i (by omega) h', vL (i - 1) (by omega) (by omega)]
      have e : i = (i - 1) + 1 := by omega
      conv_lhs => rw [e, ps]
      nlinarith [pp (i - 1)]
  have P2 : ∀ j, k + 1 ≤ j → j ≤ 2 * k → q (j - 1) - 1 / 2 ≤ 4 * δ * (q j - 1 / 2) := by
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [show k + 1 - 1 = k by omega, vk, vR (k + 1) (by omega) (by omega)]
      nlinarith [pp (2 * k - (k + 1))]
    rcases Nat.eq_or_lt_of_le h2 with h' | h'
    · rw [h', vE, vR (2 * k - 1) (by omega) (by omega)]
      rw [show 2 * k - (2 * k - 1) = 1 by omega]; simp; linarith
    · rw [vR j (by omega) h', vR (j - 1) (by omega) (by omega)]
      have e : 2 * k - (j - 1) = (2 * k - j) + 1 := by omega
      rw [e, ps]; nlinarith [pp (2 * k - j)]
  refine ⟨⟨by rw [hn]; omega, v0, by rw [hn]; exact vE, fun i j h hj => mono i j h (by rw [hn] at hj; exact hj)⟩, ?_⟩
  intro i j hi hij hj
  rw [hn] at hj
  change q (j - 1) - q i ≤ 4 * δ * (q j - q (i - 1))
  rcases Nat.lt_or_ge k j with hjk | hjk
  · rcases Nat.lt_or_ge k i with hik | hik
    · -- both right
      have a := P2 j (by omega) hj
      have b := monole k (i - 1) (by omega) (by omega)
      have c := monole (i - 1) i (by omega) (by omega)
      rw [vk] at b
      have d : 4 * δ * (q i - 1 / 2) ≤ q (i - 1) - 1 / 2 + (q i - q (i - 1)) := by
        nlinarith
      nlinarith
    · have a := P2 j (by omega) hj
      have b := P1 i hi hik
      nlinarith
  · have a := P1 i hi (by omega)
    have b := monole j k hjk (by omega)
    have c := monole (j - 1) j (by omega) (by omega)
    rw [vk] at b
    nlinarith
