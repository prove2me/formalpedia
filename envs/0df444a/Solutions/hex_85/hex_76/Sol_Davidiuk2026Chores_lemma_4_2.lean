-- Prove2me | solution 1 for Davidiuk2026Chores.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T21:08:39.542855+00:00
-- url     : https://prove2.me/submissions/bd0d7f07-ae34-4e00-a43f-63ac8a8994ec

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib
open Davidiuk2026Chores

open Finset

theorem solution (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t0 : Fin n) (ht0 : t0.val = (univ.filter fun i => r i < 1).card)
    (h2 : mA * t0.val ≤ mB * (n - t0.val)) :
    WProper r mA mB t0 (if t0.val = 0 then mB else 0) := by
  by_cases h0 : t0.val = 0
  · intro i hi
    exfalso
    have : i.val < t0.val := hi
    omega
  rw [if_neg h0]
  have hlt : ∀ i : Fin n, i < t0 → r i < 1 := by
    intro i hi
    by_contra hc
    push Not at hc
    have hsub : (univ.filter fun j => r j < 1) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      push Not at hji
      have := hmono hji
      linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, ← ht0] at this
    have : i.val < t0.val := hi
    omega
  set b := bvec mB t0 0 with hbdef
  have hb_ge : ∀ i : Fin n, i < t0 → mB / t0.val ≤ b i := by
    intro i hi
    simp only [hbdef, bvec, if_pos hi, Nat.sub_zero]
    exact Nat.le_add_right _ _
  have hρ0 : (0 : ℝ) ≤ r t0 := (hr t0).le
  have hcard : (univ.filter (fun j : Fin n => t0 ≤ j)).card = n - t0.val := by
    rw [show (univ.filter (fun j : Fin n => t0 ≤ j)) = Finset.Ici t0 by ext; simp, Fin.card_Ici]
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨t0, Finset.mem_univ _⟩
  have inv : ∀ s, s ≤ mA → (∀ i, i < t0 → wf (r t0) b s i = 0) ∧ ∑ j, wf (r t0) b s j = s := by
    intro s
    induction s with
    | zero => intro _; simp [wf]
    | succ s ih =>
      intro hs
      obtain ⟨ha, hsum⟩ := ih (by omega)
      set a := wf (r t0) b s with hadef
      obtain ⟨j0, hj0m, hj0⟩ :=
        (Finset.univ.filter (fun j : Fin n => t0 ≤ j)).exists_min_image a ⟨t0, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0m hj0
      have hsumge : ∑ j ∈ univ.filter (fun j : Fin n => t0 ≤ j), a j = s := by
        rw [← hsum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with h
        · rfl
        · rw [ha j (lt_of_not_ge h)]
      have hmul : (n - t0.val) * a j0 ≤ s := by
        rw [← hsumge, ← hcard]
        have := Finset.card_nsmul_le_sum (univ.filter (fun j : Fin n => t0 ≤ j)) a (a j0)
          (fun j hj => hj0 j (by simpa using hj))
        simpa using this
      have hj0le : a j0 ≤ mB / t0.val := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        by_contra hc
        push Not at hc
        have hd : 0 < n - t0.val := by have := t0.isLt; omega
        have e0 : mB * (n - t0.val) < a j0 * t0.val * (n - t0.val) :=
          Nat.mul_lt_mul_of_pos_right hc hd
        have e1 := Nat.mul_le_mul_right t0.val hmul
        have e2 : s * t0.val < mA * t0.val := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have e3 : a j0 * t0.val * (n - t0.val) = (n - t0.val) * a j0 * t0.val := by ring
        omega
      have hbj0 : b j0 = 0 := by
        simp [hbdef, bvec, not_lt.2 hj0m]
      have hmin : ∀ i, (a j0 : ℝ) + r t0 * b j0 ≤ (a i : ℝ) + r t0 * b i := by
        intro i
        rw [hbj0]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        have hbi : (0 : ℝ) ≤ b i := Nat.cast_nonneg _
        by_cases hi : i < t0
        · rw [ha i hi]
          simp only [Nat.cast_zero, zero_add]
          have h1 : (a j0 : ℝ) ≤ b i := by exact_mod_cast hj0le.trans (hb_ge i hi)
          have h2 : (1 : ℝ) ≤ r t0 := by
            by_contra hc
            push Not at hc
            have hsub : Finset.Iic t0 ⊆ (univ.filter fun j => r j < 1) := by
              intro j hj
              rw [Finset.mem_Iic] at hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact lt_of_le_of_lt (hmono hj) hc
            have := Finset.card_le_card hsub
            rw [Fin.card_Iic, ← ht0] at this
            omega
          nlinarith
        · have h1 : (a j0 : ℝ) ≤ a i := by exact_mod_cast hj0 i (not_lt.1 hi)
          nlinarith
      have hstep : ∃ idx : Fin n, t0 ≤ idx ∧
          wf (r t0) b (s + 1) = Function.update a idx (a idx + 1) := by
        rw [show wf (r t0) b (s + 1) = wfStep (r t0) b a from rfl]
        unfold wfStep
        rw [dif_pos hn]
        refine ⟨_, ?_, rfl⟩
        refine le_trans hj0m (Finset.le_max' _ j0 ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_antisymm (Finset.le_inf' hn _ (fun i _ => hmin i))
          (Finset.inf'_le (fun j => (a j : ℝ) + r t0 * b j) (Finset.mem_univ j0))
      obtain ⟨idx, hidx, heq⟩ := hstep
      rw [heq]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hi hidx))]
        exact ha i hi
      · rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
        have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ idx)
        rw [← Finset.sdiff_singleton_eq_erase] at this
        omega
  intro i hi
  have h := (inv mA le_rfl).1 i hi
  simp only [avec]
  rw [h]
  simpa using hr i


