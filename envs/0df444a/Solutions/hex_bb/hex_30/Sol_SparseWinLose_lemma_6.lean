-- Prove2me | solution 1 for SparseWinLose.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:56:35.996482+00:00
-- url     : https://prove2.me/submissions/59323afe-e957-4749-bf0a-bc5e3740bc88

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose.L6

lemma cnt_one {N : ℕ} (v : Fin N → ℝ) (x : Fin N) (h : ∀ c, v c = 1 ↔ c = x) :
    cnt v {1} = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
    Finset.mem_singleton]
  convert h c

end SparseWinLose.L6

open SparseWinLose SparseWinLose.L6 in
theorem solution (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : k ≤ m) :
    ExtendsBy (· = 1) B (TypeOne.simB k B) := by
  classical
  let ρ : Fin n → Fin (2 * k + n) := fun i => ⟨2 * k + i.val, by omega⟩
  let γ : Fin m → Fin (3 * k + (m - k)) := fun j =>
    if h : j.val < k then ⟨3 * j.val + 2, by omega⟩ else ⟨3 * k + (j.val - k), by omega⟩
  refine ⟨ρ, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; simp only [ρ, Fin.mk_lt_mk]; exact Nat.add_lt_add_left hab _
  · intro a b hab
    have hab' : a.val < b.val := hab
    simp only [γ]
    split_ifs with h1 h2 h2 <;> simp only [Fin.mk_lt_mk] <;> omega
  · intro i j
    simp only [TypeOne.simB, ρ, γ]
    by_cases hj : j.val < k
    · simp only [hj, dif_pos]
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [getE]
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
    · simp only [hj, dif_neg, not_false_eq_true]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [getE]
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
  · intro r hr
    have hr' : r.val < 2 * k := by
      by_contra h
      exact hr ⟨⟨r.val - 2 * k, by omega⟩, Fin.ext (by simp [ρ]; omega)⟩
    have hv : ∀ c, TypeOne.simB k B r c = 0 ∨ TypeOne.simB k B r c = 1 := by
      intro c
      simp only [TypeOne.simB, TypeOne.T, if_pos hr']
      split_ifs <;> simp
    refine ⟨hv, cnt_one _ ⟨3 * (r.val / 2) + (1 - r.val % 2), by omega⟩ ?_⟩
    intro c
    simp only [TypeOne.simB, TypeOne.T, if_pos hr', Fin.ext_iff]
    constructor
    · intro h
      split_ifs at h with h1 h2 <;> norm_num at h
      omega
    · intro h
      rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)]
  · intro c hc
    have hc' : c.val < 3 * k ∧ c.val % 3 ≠ 2 := by
      by_contra h
      rcases not_and_or.mp h with h | h
      · exact hc ⟨⟨k + (c.val - 3 * k), by omega⟩, Fin.ext (by
          simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
      · push Not at h
        by_cases h3 : c.val < 3 * k
        · exact hc ⟨⟨c.val / 3, by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_pos (show c.val / 3 < k by omega)]; simp; omega)⟩
        · exact hc ⟨⟨k + (c.val - 3 * k), by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
    have hv : ∀ r, TypeOne.simB k B r c = 0 ∨ TypeOne.simB k B r c = 1 := by
      intro r
      simp only [TypeOne.simB, TypeOne.T]
      split_ifs <;> simp_all
    refine ⟨hv, cnt_one _ ⟨2 * (c.val / 3) + (1 - c.val % 3), by omega⟩ ?_⟩
    intro r
    simp only [TypeOne.simB, TypeOne.T, Fin.ext_iff]
    constructor
    · intro h
      split_ifs at h with h1 h2 h3 <;> norm_num at h
      all_goals omega
    · intro h
      rw [if_pos (by omega), if_pos ⟨by omega, by omega, by omega⟩, if_pos (by omega)]
