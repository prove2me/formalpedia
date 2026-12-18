-- Prove2me | solution 1 for SparseWinLose.theorem_5
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:24:01.446729+00:00
-- url     : https://prove2.me/submissions/a364a727-6580-4933-8d4b-a8058d4299d1

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

open Finset

namespace SparseWinLose.T5Dis

open TypeTwo

/-- the stage 3 game with a column of four 1s -/
def A0 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0]]
def B0 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]

noncomputable def xs0 : Fin (3 * 1 + 4) → ℝ := fun r => if r.val < 3 then 1 / 3 else 0
noncomputable def ys0 : Fin (4 * 1 + (2 - 1)) → ℝ := fun c => if c.val < 3 then 1 / 3 else 0

lemma cnt_le_card {L : ℕ} (v : Fin L → ℝ) (S : Set ℝ) : cnt v S ≤ L := by
  unfold cnt
  classical
  exact (card_filter_le _ _).trans (by simp)

lemma cnt_zero {L : ℕ} (v : Fin L → ℝ) (S : Set ℝ) (h : ∀ i, v i ∉ S) : cnt v S = 0 := by
  unfold cnt
  classical
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _; exact h i

lemma cnt_all {L : ℕ} (v : Fin L → ℝ) (S : Set ℝ) (h : ∀ i, v i ∈ S) : cnt v S = L := by
  unfold cnt
  classical
  rw [filter_true_of_mem (fun i _ => h i)]; simp

lemma stage3 : IsStage3Game A0 B0 := by
  refine ⟨⟨fun j => ⟨fun i => ?_, (cnt_le_card _ _).trans (by norm_num), ?_⟩, fun i => ?_⟩,
    ⟨fun j => ⟨fun i => ?_, (cnt_le_card _ _).trans (by norm_num), ?_⟩, fun i => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [A0]
  · rw [cnt_zero]; · norm_num
    intro i; fin_cases i <;> fin_cases j <;> simp [A0]
  · left; refine ⟨fun j => ?_, (cnt_le_card _ _).trans (by norm_num)⟩
    fin_cases i <;> fin_cases j <;> simp [A0]
  · fin_cases i <;> fin_cases j <;> simp [B0, tr]
  · rw [cnt_zero]; · norm_num
    intro i; fin_cases i <;> fin_cases j <;> simp [B0, tr]
  · left; refine ⟨fun j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [B0, tr]
    · -- a column of B0 has two 1s
      unfold cnt
      classical
      have : (univ.filter (fun j : Fin 4 => tr B0 i j ∈ ({1} : Set ℝ))).card ≤ 2 := by
        fin_cases i
        · calc _ ≤ ({0, 1} : Finset (Fin 4)).card := card_le_card (by
                intro j hj; simp at hj; fin_cases j <;> simp_all [B0, tr])
            _ = 2 := rfl
        · calc _ ≤ ({2, 3} : Finset (Fin 4)).card := card_le_card (by
                intro j hj; simp at hj; fin_cases j <;> simp_all [B0, tr])
            _ = 2 := rfl
      exact le_trans this (by norm_num)

lemma nsf : NonSimpleFirst 1 A0 := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, Fin.val_zero, zero_lt_one, true_iff]
    rintro ⟨-, h⟩
    rw [cnt_all] at h
    · norm_num at h
    · intro i; fin_cases i <;> simp [A0]
  · simp only [Fin.mk_one, Fin.val_one, lt_self_iff_false, false_iff, not_not]
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [A0]
    · rw [cnt_zero]; · norm_num
      intro i; fin_cases i <;> simp [A0]

lemma brow : ∀ i, ∃ j, B0 i j ≠ 0 := by
  intro i; fin_cases i
  · exact ⟨0, by simp [B0]⟩
  · exact ⟨0, by simp [B0]⟩
  · exact ⟨1, by simp [B0]⟩
  · exact ⟨1, by simp [B0]⟩

/-- the number of 1s of column 0 above row `r` -/
lemma filt (r : ℕ) (hr : r ≤ 4) :
    (open Classical in ((range r).filter (fun r' => getE A0 r' 0 = 1))).card = r := by
  classical
  rw [filter_true_of_mem]; · simp
  intro r' hr'
  have : r' < 4 := by have := mem_range.1 hr'; omega
  unfold getE; rw [dif_pos ⟨this, by norm_num⟩]
  interval_cases r' <;> simp [A0]

lemma encv (i : ℕ) (hi : i < 4) (p : ℕ) :
    enc A0 i 0 p = if p = (if i < 2 then 0 else if i = 2 then 1 else 2) then 1 else 0 := by
  unfold enc
  have h1 : getE A0 i 0 = 1 := by
    unfold getE; rw [dif_pos ⟨hi, by norm_num⟩]; interval_cases i <;> simp [A0]
  rw [h1, if_neg (by norm_num), if_pos rfl]
  simp only
  rw [filt i hi.le]

lemma rowsum (r : Fin (3 * 1 + 4)) :
    simA 1 A0 r 0 + simA 1 A0 r 1 + simA 1 A0 r 2 = 1 := by
  fin_cases r <;> simp [simA, S] <;> norm_num [encv]

lemma colval (c : Fin (4 * 1 + (2 - 1))) :
    simB 1 B0 0 c + simB 1 B0 1 c + simB 1 B0 2 c = if c.val < 3 then 1 else 0 := by
  fin_cases c <;> simp [simB, T]

lemma xs_mem : xs0 ∈ stdSimplex ℝ (Fin (3 * 1 + 4)) := by
  refine ⟨fun r => by unfold xs0; split_ifs <;> norm_num, ?_⟩
  simp [Fin.sum_univ_succ, xs0]; norm_num

lemma ys_mem : ys0 ∈ stdSimplex ℝ (Fin (4 * 1 + (2 - 1))) := by
  refine ⟨fun r => by unfold ys0; split_ifs <;> norm_num, ?_⟩
  simp [Fin.sum_univ_succ, ys0]; norm_num

lemma payoff_row' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ i, x i * ∑ j, M i j * y j := by
  unfold payoff; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_; ring

lemma payoff_col' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ j, y j * ∑ i, x i * M i j := by
  unfold payoff; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_; ring

lemma upay (r : Fin (3 * 1 + 4)) : ∑ c, simA 1 A0 r c * ys0 c = 1 / 3 := by
  have h := rowsum r
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ys0]
  simp
  have e : simA 1 A0 r 0 + simA 1 A0 r 1 + simA 1 A0 r 2 = 1 := h
  norm_num at e ⊢
  linarith

lemma vpay (c : Fin (4 * 1 + (2 - 1))) :
    ∑ r, xs0 r * simB 1 B0 r c = if c.val < 3 then 1 / 3 else 0 := by
  have h := colval c
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs0]
  simp
  split_ifs at h ⊢ with hc <;> norm_num at h ⊢ <;> linarith

lemma wsne : IsEpsWSNE 0 (simA 1 A0) (simB 1 B0) xs0 ys0 := by
  refine ⟨xs_mem, ys_mem, fun i _ x' hx' => ?_, fun j hj y' hy' => ?_⟩
  · rw [payoff_row', payoff_row']
    simp only [upay, ← sum_mul, hx'.2]
    rw [(single_mem_stdSimplex ℝ i).2]; norm_num
  · rw [payoff_col', payoff_col']
    simp only [vpay]
    have hj' : j.val < 3 := by
      by_contra h; unfold ys0 at hj; rw [if_neg h] at hj; exact lt_irrefl _ hj
    have e1 : ∑ x, y' x * (if (x : ℕ) < 3 then (1:ℝ) / 3 else 0) ≤ 1 / 3 := by
      calc _ ≤ ∑ x, y' x * (1 / 3) := sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hy'.1 x)
        _ = 1 / 3 := by rw [← sum_mul, hy'.2, one_mul]
    have e2 : ∑ x, (Pi.single j (1:ℝ) : _ → ℝ) x * (if (x : ℕ) < 3 then (1:ℝ) / 3 else 0) = 1 / 3 := by
      rw [sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp [hj']
    linarith

end SparseWinLose.T5Dis

open SparseWinLose in
theorem solution : ¬ (∃ C : ℝ, ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (3 * k + n) → ℝ) (ys : Fin (4 * k + (m - k)) → ℝ),
      IsStage3Game A B →
      TypeTwo.NonSimpleFirst k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (96 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeTwo.simA k A) (TypeTwo.simB k B) xs ys →
      0 < ∑ i, TypeTwo.transXpre k xs i ∧ 0 < ∑ j, TypeTwo.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeTwo.transX k xs)
          (TypeTwo.transY ε k ys)) := by
  rintro ⟨C, hC⟩
  have h := (hC 4 2 1 T5Dis.A0 T5Dis.B0 0 T5Dis.xs0 T5Dis.ys0 T5Dis.stage3 T5Dis.nsf T5Dis.brow
    (by norm_num) T5Dis.wsne).1
  simp [TypeTwo.transXpre, T5Dis.xs0, Fin.sum_univ_succ] at h
