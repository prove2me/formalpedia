-- Prove2me | solution 1 for SparseWinLose.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:59:08.233159+00:00
-- url     : https://prove2.me/submissions/c406d871-86af-4d57-a04e-747b3f76e0c9

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose.L9

lemma cnt_le_two {N : ℕ} (v : Fin N → ℝ) (x y : Fin N) (h : ∀ c, v c = 1 → c = x ∨ c = y) :
    cnt v {1} ≤ 2 := by
  classical
  unfold cnt
  refine le_trans (Finset.card_le_card (t := {x, y}) ?_) Finset.card_le_two
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hc
  rcases h c hc with h | h <;> simp [h]

end SparseWinLose.L9

open SparseWinLose SparseWinLose.L9 in
theorem solution (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : 2 * k ≤ m) :
    ExtendsBy (· ≤ 2) B (Dual.simB k B) := by
  classical
  let ρ : Fin n → Fin (4 * k + n) := fun i => ⟨4 * k + i.val, by omega⟩
  let γ : Fin m → Fin (5 * k + (m - 2 * k)) := fun j =>
    if h : j.val < 2 * k then ⟨5 * (j.val / 2) + 3 + j.val % 2, by omega⟩
    else ⟨5 * k + (j.val - 2 * k), by omega⟩
  refine ⟨ρ, γ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; simp only [ρ, Fin.mk_lt_mk]; exact Nat.add_lt_add_left hab _
  · intro a b hab
    have hab' : a.val < b.val := hab
    simp only [γ]
    split_ifs with h1 h2 h2 <;> simp only [Fin.mk_lt_mk] <;> omega
  · intro i j
    simp only [Dual.simB, ρ, γ]
    by_cases hj : j.val < 2 * k
    · simp only [hj, dif_pos]
      rw [if_neg (by omega), if_pos (by omega)]
      simp only [getE]
      rcases Nat.mod_two_eq_zero_or_one j.val with h2 | h2
      · rw [if_pos (by omega), dif_pos ⟨by omega, by omega⟩]
        congr 1 <;> apply Fin.ext <;> simp <;> omega
      · rw [if_neg (by omega), if_pos (by omega), dif_pos ⟨by omega, by omega⟩]
        congr 1 <;> apply Fin.ext <;> simp <;> omega
    · simp only [hj, dif_neg, not_false_eq_true]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [getE]
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
  · intro r hr
    have hr' : r.val < 4 * k := by
      by_contra h
      exact hr ⟨⟨r.val - 4 * k, by omega⟩, Fin.ext (by simp [ρ]; omega)⟩
    have hv : ∀ c, Dual.simB k B r c = 0 ∨ Dual.simB k B r c = 1 := by
      intro c
      simp only [Dual.simB, Dual.T1, Dual.T2, if_pos hr']
      split_ifs <;> simp
    refine ⟨hv, cnt_le_two _ ⟨5 * (r.val / 4) + (1 - r.val % 2), by omega⟩
      ⟨5 * (r.val / 4) + 2 * (1 - r.val % 2), by omega⟩ ?_⟩
    intro c h
    simp only [Dual.simB, Dual.T1, Dual.T2, if_pos hr', Fin.ext_iff] at h ⊢
    split_ifs at h <;> norm_num at h <;> omega
  · intro c hc
    have hc' : c.val < 5 * k ∧ c.val % 5 < 3 := by
      by_contra h
      rcases not_and_or.mp h with h | h
      · exact hc ⟨⟨2 * k + (c.val - 5 * k), by omega⟩, Fin.ext (by
          simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
      · push Not at h
        by_cases h3 : c.val < 5 * k
        · exact hc ⟨⟨2 * (c.val / 5) + (c.val % 5 - 3), by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_pos (show 2 * (c.val / 5) + (c.val % 5 - 3) < 2 * k by omega)]
            simp; omega)⟩
        · exact hc ⟨⟨2 * k + (c.val - 5 * k), by omega⟩, Fin.ext (by
            simp only [γ]; rw [dif_neg (by omega)]; simp; omega)⟩
    have hv : ∀ r, Dual.simB k B r c = 0 ∨ Dual.simB k B r c = 1 := by
      intro r
      simp only [Dual.simB, Dual.T1, Dual.T2]
      split_ifs <;> simp_all
    have hp : c.val % 5 = 0 ∨ c.val % 5 = 1 ∨ c.val % 5 = 2 := by omega
    refine ⟨hv, ?_⟩
    rcases hp with hp | hp | hp
    · refine cnt_le_two _ ⟨4 * (c.val / 5) + 1, by omega⟩ ⟨4 * (c.val / 5) + 3, by omega⟩ ?_
      intro r h
      simp only [Dual.simB, Dual.T1, Dual.T2, Fin.ext_iff] at h ⊢
      split_ifs at h <;> norm_num at h <;> omega
    · refine cnt_le_two _ ⟨4 * (c.val / 5), by omega⟩ ⟨4 * (c.val / 5), by omega⟩ ?_
      intro r h
      simp only [Dual.simB, Dual.T1, Dual.T2, Fin.ext_iff] at h ⊢
      split_ifs at h <;> norm_num at h <;> omega
    · refine cnt_le_two _ ⟨4 * (c.val / 5) + 2, by omega⟩ ⟨4 * (c.val / 5) + 2, by omega⟩ ?_
      intro r h
      simp only [Dual.simB, Dual.T1, Dual.T2, Fin.ext_iff] at h ⊢
      split_ifs at h <;> norm_num at h <;> omega
