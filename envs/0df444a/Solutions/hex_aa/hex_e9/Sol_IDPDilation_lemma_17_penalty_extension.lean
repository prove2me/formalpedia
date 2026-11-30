-- Prove2me | solution 1 for IDPDilation.lemma_17_penalty_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:40.151188+00:00
-- url     : https://prove2.me/submissions/a7f05d77-7b14-445a-885b-ea445301d8ec

import Mathlib

theorem solution {n : ℕ} (L R : Fin n → ℤ) (hLR : ∀ j, L j ≤ R j)
    (f : Fin n → ℤ → ℝ) (hf0 : ∀ j t, L j ≤ t → t ≤ R j → 0 ≤ f j t)
    (hconv : ∀ j t, L j < t → t < R j → 2 * f j t ≤ f j (t - 1) + f j (t + 1))
    (S : ℝ) (hslope : ∀ j t, L j ≤ t → t < R j → |f j (t + 1) - f j t| ≤ S)
    (hbig : ∀ y : Fin n → ℤ, (∀ j, L j ≤ y j ∧ y j ≤ R j) → ∑ j, f j (y j) < S)
    (ft : Fin n → ℤ → ℝ)
    (hft : ∀ j t, ft j t = if t < L j then f j (L j) + S * ((L j - t : ℤ) : ℝ)
      else if R j < t then f j (R j) + S * ((t - R j : ℤ) : ℝ) else f j t) :
    (∀ j t, 2 * ft j t ≤ ft j (t - 1) + ft j (t + 1)) ∧
    (∀ y x : Fin n → ℤ, (∀ j, L j ≤ y j ∧ y j ≤ R j) → ¬ (∀ j, L j ≤ x j ∧ x j ≤ R j) →
      ∑ j, ft j (y j) < ∑ j, ft j (x j)) := by
  -- S is nonnegative: test `hbig` at the corner `L`
  have hS0 : 0 ≤ S := by
    have h := hbig L (fun j => ⟨le_rfl, hLR j⟩)
    have : 0 ≤ ∑ j, f j (L j) := Finset.sum_nonneg (fun j _ => hf0 j _ le_rfl (hLR j))
    linarith
  have hleft : ∀ j t, t ≤ L j → ft j t = f j (L j) + S * ((L j - t : ℤ) : ℝ) := by
    intro j t ht
    rw [hft]
    rcases lt_or_eq_of_le ht with h | h
    · rw [if_pos h]
    · subst h
      have h2 : ¬ R j < L j := by have := hLR j; omega
      simp [h2]
  have hright : ∀ j t, R j ≤ t → ft j t = f j (R j) + S * ((t - R j : ℤ) : ℝ) := by
    intro j t ht
    rw [hft]
    have h1 : ¬ t < L j := by have := hLR j; omega
    rw [if_neg h1]
    rcases lt_or_eq_of_le ht with h | h
    · rw [if_pos h]
    · subst h; simp
  have hmid : ∀ j t, L j ≤ t → t ≤ R j → ft j t = f j t := by
    intro j t h1 h2
    rw [hft, if_neg (by omega), if_neg (by omega)]
  have hslope' : ∀ j t, L j ≤ t → t < R j →
      f j (t + 1) - f j t ≤ S ∧ f j t - f j (t + 1) ≤ S := by
    intro j t h1 h2
    have := abs_le.mp (hslope j t h1 h2)
    constructor <;> linarith [this.1, this.2]
  refine ⟨fun j t => ?_, fun y x hy hx => ?_⟩
  · rcases lt_trichotomy t (L j) with htL | htL | htL
    · rw [hleft j t htL.le, hleft j (t - 1) (by omega), hleft j (t + 1) (by omega)]
      push_cast; linarith
    · subst htL
      rw [hleft j (L j - 1) (by omega), hleft j (L j) le_rfl]
      rcases lt_or_eq_of_le (hLR j) with hLR' | hLR'
      · rw [hmid j (L j + 1) (by omega) (by omega)]
        have := (hslope' j (L j) le_rfl hLR').2
        push_cast
        simp only [sub_self, mul_zero, add_zero, sub_sub_cancel]
        linarith
      · rw [hright j (L j + 1) (by omega), ← hLR']
        push_cast
        simp only [sub_self, mul_zero, add_zero, sub_sub_cancel, add_sub_cancel_left]
        linarith
    · rcases lt_trichotomy t (R j) with htR | htR | htR
      · rw [hmid j t htL.le htR.le, hmid j (t - 1) (by omega) (by omega),
          hmid j (t + 1) (by omega) (by omega)]
        exact hconv j t htL htR
      · subst htR
        rw [hright j (R j + 1) (by omega), hright j (R j) le_rfl,
          hmid j (R j - 1) (by omega) (by omega)]
        have := (hslope' j (R j - 1) (by omega) (by omega)).1
        rw [sub_add_cancel] at this
        push_cast
        simp only [sub_self, mul_zero, add_zero, add_sub_cancel_left]
        linarith
      · rw [hright j t htR.le, hright j (t - 1) (by omega), hright j (t + 1) (by omega)]
        push_cast; linarith
  · -- every extended term is nonnegative
    have hnn : ∀ j t, 0 ≤ ft j t := by
      intro j t
      rcases lt_or_ge t (L j) with h1 | h1
      · rw [hleft j t h1.le]
        have : (0 : ℝ) ≤ ((L j - t : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ L j - t)
        have := hf0 j (L j) le_rfl (hLR j)
        positivity
      · rcases le_or_gt t (R j) with h2 | h2
        · rw [hmid j t h1 h2]; exact hf0 j t h1 h2
        · rw [hright j t h2.le]
          have : (0 : ℝ) ≤ ((t - R j : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - R j)
          have := hf0 j (R j) (hLR j) le_rfl
          positivity
    push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    have hbig₀ : S ≤ ft j₀ (x j₀) := by
      by_cases h : L j₀ ≤ x j₀
      · have h2 : R j₀ < x j₀ := hj₀ h
        rw [hright j₀ _ h2.le]
        have : (1 : ℝ) ≤ ((x j₀ - R j₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ x j₀ - R j₀)
        have := hf0 j₀ (R j₀) (hLR j₀) le_rfl
        nlinarith
      · push Not at h
        rw [hleft j₀ _ h.le]
        have : (1 : ℝ) ≤ ((L j₀ - x j₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ L j₀ - x j₀)
        have := hf0 j₀ (L j₀) le_rfl (hLR j₀)
        nlinarith
    have hsx : ft j₀ (x j₀) ≤ ∑ j, ft j (x j) :=
      Finset.single_le_sum (f := fun j => ft j (x j)) (fun j _ => hnn j _) (Finset.mem_univ j₀)
    have hsy : ∑ j, ft j (y j) = ∑ j, f j (y j) :=
      Finset.sum_congr rfl (fun j _ => hmid j _ (hy j).1 (hy j).2)
    have := hbig y hy
    linarith
