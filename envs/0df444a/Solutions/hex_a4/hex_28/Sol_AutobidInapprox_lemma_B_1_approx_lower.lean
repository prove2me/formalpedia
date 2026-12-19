-- Prove2me | solution 1 for AutobidInapprox.lemma_B_1_approx_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:59:52.419115+00:00
-- url     : https://prove2.me/submissions/15f79bbc-1910-4e40-a899-bc28fae9a7a6

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem rbl_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem rbl_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

end AutobidInapprox

open AutobidInapprox in
theorem solution (r v M β : ℝ) (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hM : 2 ≤ M) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (h : (reserveGadget r v M).IsApproxEquilibrium β m x) :
    2 * (1 - β) ≤ m 1 := by
  set G := reserveGadget r v M with hG
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hGM : G.M = M := rfl
  have bid : ∀ i j, G.bid m i j = m i * G.val i j := fun _ _ => rfl
  have v00 : G.val 0 0 = 0 := by simp [hG, reserveGadget]
  have v01 : G.val 0 1 = 2 * r := by simp [hG, reserveGadget]
  have v02 : G.val 0 2 = r := by simp [hG, reserveGadget]
  have v10 : G.val 1 0 = r / 2 := by simp [hG, reserveGadget]
  have v11 : G.val 1 1 = r := by simp [hG, reserveGadget]
  have v12 : G.val 1 2 = r / 2 := by simp [hG, reserveGadget]
  have v20 : G.val 2 0 = 0 := by simp [hG, reserveGadget]
  have ha := (hm 0).1
  have hb := (hm 1).1
  have h1β : 0 < 1 - β := by linarith
  by_cases hMeq : m 1 = M
  · rw [hMeq]; linarith
  have hzero_of : ∀ i, G.val i 0 = 0 → x i 0 = 0 := by
    intro i hvi
    by_contra hne
    have hp := lt_of_le_of_ne (hx i 0).1 (Ne.symm hne)
    have k := htop i 0 hp 1
    rw [bid, bid, v10, hvi, mul_zero] at k
    have : 0 < (1 - β) * (m 1 * (r / 2)) := by
      apply mul_pos h1β; apply mul_pos (by linarith); linarith
    linarith
  have hx10 : x 1 0 = 1 := by
    have := hsum 0
    rw [Fin.sum_univ_three, hzero_of 0 v00, hzero_of 2 v20] at this; linarith
  have h10 : G.highestOther m 1 0 ≤ 0 := by
    apply rbl_ho_le G m 1 0 le_rfl
    intro i' hi'
    fin_cases i'
    · simp [bid, v00]
    · exact absurd rfl hi'
    · simp [bid, v20]
  rcases lt_or_eq_of_le (hx 1 1).1 with hpos | hzero
  · -- Autobidder 2 wins part of item 2: near-top against Autobidder 1
    have k := htop 1 1 hpos 0
    rw [bid, bid, v01, v11] at k
    have k1 : (1 - β) * (2 * r) ≤ (1 - β) * (m 0 * (2 * r)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    have : 2 * (1 - β) * r ≤ m 1 * r := by linarith
    exact le_of_mul_le_mul_right this hr
  · -- otherwise maximal pacing forces part of the target item
    have k := hpace 1 (by rw [hGM]; exact hMeq)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hx10, ← hzero, v10, v11, v12] at k
    have hn := rbl_ho_nonneg G m 1 0
    have hx12 := (hx 1 2).1
    have hx12pos : 0 < x 1 2 := by
      by_contra hc
      have h0 : x 1 2 = 0 := le_antisymm (not_lt.1 hc) hx12
      rw [h0] at k
      have : (1 + β) * (1 * G.highestOther m 1 0 + 0 * G.highestOther m 1 1 +
          0 * G.highestOther m 1 2) ≤ 0 := by
        simp only [zero_mul, add_zero, one_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h10
      linarith
    have k2 := htop 1 2 hx12pos 0
    rw [bid, bid, v02, v12] at k2
    have k1 : (1 - β) * r ≤ (1 - β) * (m 0 * r) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    have : 2 * (1 - β) * r ≤ m 1 * r := by linarith
    exact le_of_mul_le_mul_right this hr
