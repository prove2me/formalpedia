-- Prove2me | solution 1 for Miyadera2026.kohno
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:43:20.822383+00:00
-- url     : https://prove2.me/submissions/8a3d85a1-0b40-44bd-9da4-c6318e268ae9

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Theorems.hex_1c.hex_ec.Thm_Miyadera2026_small_n
import Theorems.hex_90.hex_e9.Thm_Miyadera2026_large_n
import Theorems.hex_57.hex_23.Thm_Miyadera2026_W_sign
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Miyadera2026

private noncomputable def scoreAt (w : ℕ → ℝ) (n : ℕ) (i : Fin n) (b : Bool) : ℝ :=
  ∑ e ∈ keys n, if b = e i then w (surplus e).toNat else 0

private theorem score_eq_sum_scoreAt (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) :
    score w n s = ∑ i, scoreAt w n i (s i) := by
  classical
  unfold score scoreAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem scoreAt_difference (w : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    scoreAt w n i true - scoreAt w n i false = Dw w n i := by
  rw [scoreAt, scoreAt, ← Finset.sum_sub_distrib, Dw]
  apply Finset.sum_congr rfl
  intro e _
  cases e i <;> simp [sgn]

private theorem best_by_sign (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool)
    (hs : ∀ i, (s i = true → 0 < Dw w n i) ∧ (s i = false → Dw w n i < 0)) :
    IsUniqueOptimal w n s := by
  intro t ht
  rw [score_eq_sum_scoreAt, score_eq_sum_scoreAt]
  have step (i : Fin n) (hi : t i ≠ s i) : scoreAt w n i (t i) < scoreAt w n i (s i) := by
    have heq := scoreAt_difference w n i
    cases hti : t i <;> cases hsi : s i
    · exact (hi (hti.trans hsi.symm)).elim
    · linarith [(hs i).1 hsi]
    · linarith [(hs i).2 hsi]
    · exact (hi (hti.trans hsi.symm)).elim
  have ex : ∃ i, t i ≠ s i := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨i, hi⟩ := ex
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, step i hi⟩
  by_cases hj : t j = s j
  · rw [hj]
  · exact (step j hj).le

namespace Miyadera2026

private theorem kohno_of_sign (n : ℕ)
    (hs : ∀ i : Fin n,
      ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i)) :
    IsUniqueOptimal (fun _ => 1) n (pattern n) := by
  apply best_by_sign
  intro i
  have heq : Dw (fun _ => 1) n i = (D n i : ℝ) := by
    simp [Dw, D, Int.cast_sum]
  rw [heq]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hpat : ¬ (i.val = 2 ∨ i.val + 3 = n) := by simpa [pattern] using hi
    exact_mod_cast (hs i).2 hpat
  · have hpat : i.val = 2 ∨ i.val + 3 = n := by
      simp [pattern] at hi
      tauto
    exact_mod_cast (hs i).1 hpat

end Miyadera2026

private theorem kohno_full
    (hs : ∀ n : ℕ, 7 ≤ n → n ≤ 242 → ∀ i : Fin n,
      ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧ (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i))
    (hl : ∀ n : ℕ, 243 ≤ n → ∀ i : Fin n, D n i ≠ 0 ∧ W n i ≠ 0 ∧ (0 < D n i ↔ 0 < W n i))
    (hw : ∀ n : ℕ, 7 ≤ n → ∀ i : Fin n,
      ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧ (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i))
    (n : ℕ) (hn : 7 ≤ n) :
    (∀ i : Fin n, ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i)) ∧
    IsUniqueOptimal (fun _ => 1) n (pattern n) := by
  have signs (i : Fin n) : ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i) := by
    by_cases h : n ≤ 242
    · exact hs n hn h i
    · have hm := hl n (by omega) i
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt (fun hp => (not_lt_of_gt ((hw n hn i).1 h)) (hm.2.2.mp hp))) hm.1,
        fun h => hm.2.2.mpr ((hw n hn i).2 h)⟩
  exact ⟨signs, Miyadera2026.kohno_of_sign n signs⟩

theorem solution (n : ℕ) (hn : 7 ≤ n) :
    (∀ i : Fin n, ((i.val = 2 ∨ i.val + 3 = n) → D n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < D n i)) ∧
    IsUniqueOptimal (fun _ => 1) n (pattern n) :=
  kohno_full Miyadera2026.small_n Miyadera2026.large_n Miyadera2026.W_sign n hn
