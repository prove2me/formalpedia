-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_8_projective_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:59.733689+00:00
-- url     : https://prove2.me/submissions/96b74b43-2abd-4c0e-bbce-9187c837b295

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ (a b c d l : ℂ), a * d - b * c ≠ 0 →
      !![a, b; c, d] * !![1, 0; 0, -1] = l • (!![1, 0; 0, -1] * !![a, b; c, d]) →
        (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0)) ∧
    (∀ (p q c : ℂ), p ≠ 0 → q ≠ 0 →
      !![p, 0; 0, q] * !![p, 0; 0, q] = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
      (¬ ∃ e : ℂ, !![p, 0; 0, q] = e • (1 : Matrix (Fin 2) (Fin 2) ℂ)) →
        !![p, 0; 0, q] = p • !![1, 0; 0, -1]) ∧
    (∀ s : ℂ, ((1 / 2 : ℂ) • !![1 + s, 1 - s; 1 - s, 1 + s]) * !![1, 1; 1, -1] =
      !![1, 1; 1, -1] * !![1, 0; 0, s]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d l hdet h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    -- e00 : a = l * a, e01 : -b = l * b, e10 : c = l * (-c), e11 : -d = l * (-d)
    by_cases hl : l = 1
    · subst hl
      left; constructor
      · linear_combination -e01 / 2
      · linear_combination e10 / 2
    · right
      have ha : a = 0 := by
        have : (1 - l) * a = 0 := by linear_combination e00
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hl))
      have hd : d = 0 := by
        have : (1 - l) * d = 0 := by linear_combination e11
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hl))
      exact ⟨ha, hd⟩
  · intro p q c hp hq h hns
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
    have hpq : p ≠ q := by
      rintro rfl; exact hns ⟨p, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hq' : q = -p := by
      have : (q - p) * (q + p) = 0 := by linear_combination e11 - e00
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd (by linear_combination -h1 : p = q) hpq
      · linear_combination h1
    subst hq'
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro s
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
