-- Prove2me | solution 1 for InteractionPictureSim.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:31:04.986463+00:00
-- url     : https://prove2.me/submissions/a7324c68-7e7c-4fd0-bfea-fc5d5b7c1a1a

import Mathlib

lemma normprod_le {R : Type*} [NormedRing R] : ∀ (L : ℕ) (f : Fin (L+1) → R),
    ‖(List.ofFn f).prod‖ ≤ ∏ i, ‖f i‖ := by
  intro L
  induction L with
  | zero => intro f; simp
  | succ L ih =>
    intro f
    rw [List.ofFn_succ', List.prod_concat, Fin.prod_univ_castSucc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _))

theorem solution {R : Type*} [NormedRing R] (L : ℕ) (A B : Fin L → R) :
    ‖(List.ofFn A).prod - (List.ofFn B).prod‖ ≤
      ∑ k : Fin L, (∏ j ∈ Finset.univ.filter (fun j : Fin L => j < k), ‖A j‖) * ‖A k - B k‖ *
        (∏ j ∈ Finset.univ.filter (fun j : Fin L => k < j), ‖B j‖) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL0
    · simp [List.ofFn_succ, Finset.filter_singleton]
    have IH := ih (fun i => A i.castSucc) (fun i => B i.castSucc)
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    set PA := (List.ofFn fun i : Fin L => A i.castSucc).prod
    set PB := (List.ofFn fun i : Fin L => B i.castSucc).prod
    have hPA : ‖PA‖ ≤ ∏ j : Fin L, ‖A j.castSucc‖ := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      exact normprod_le L' _
    have e : PA * A (Fin.last L) - PB * B (Fin.last L)
        = PA * (A (Fin.last L) - B (Fin.last L)) + (PA - PB) * B (Fin.last L) := by noncomm_ring
    have h1 : ‖PA * A (Fin.last L) - PB * B (Fin.last L)‖
        ≤ ‖PA‖ * ‖A (Fin.last L) - B (Fin.last L)‖ + ‖PA - PB‖ * ‖B (Fin.last L)‖ := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.prod_filter]
    have hlast : (∏ j : Fin (L+1), if j < Fin.last L then ‖A j‖ else 1) = ∏ j : Fin L, ‖A j.castSucc‖ := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.castSucc_lt_last]
    have hlast2 : (∏ j : Fin (L+1), if Fin.last L < j then ‖B j‖ else 1) = 1 := by
      apply Finset.prod_eq_one; intro j _
      have : ¬ (Fin.last L < j) := not_lt.mpr (Fin.le_last j)
      simp [this]
    have hk : ∀ k : Fin L,
        (∏ j : Fin (L+1), if j < k.castSucc then ‖A j‖ else 1) = ∏ j : Fin L, if j < k then ‖A j.castSucc‖ else 1 := by
      intro k; rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_castSucc_iff]
      intro h; exact absurd (Fin.castSucc_lt_last k) (not_lt.mpr h.le)
    have hk2 : ∀ k : Fin L,
        (∏ j : Fin (L+1), if k.castSucc < j then ‖B j‖ else 1)
          = (∏ j : Fin L, if k < j then ‖B j.castSucc‖ else 1) * ‖B (Fin.last L)‖ := by
      intro k; rw [Fin.prod_univ_castSucc]; simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
    simp only [hlast, hlast2, hk, hk2] at *
    simp only [Finset.prod_filter] at IH
    rw [mul_one]
    have hn : 0 ≤ ‖A (Fin.last L) - B (Fin.last L)‖ := norm_nonneg _
    calc ‖PA * A (Fin.last L) - PB * B (Fin.last L)‖
        ≤ ‖PA‖ * ‖A (Fin.last L) - B (Fin.last L)‖ + ‖PA - PB‖ * ‖B (Fin.last L)‖ := h1
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hPA hn
        have h3 := mul_le_mul_of_nonneg_right IH (norm_nonneg (B (Fin.last L)))
        rw [Finset.sum_mul] at h3
        have h4 : ∑ i : Fin L, (∏ j : Fin L, if j < i then ‖A j.castSucc‖ else 1) * ‖A i.castSucc - B i.castSucc‖ *
            (∏ j : Fin L, if i < j then ‖B j.castSucc‖ else 1) * ‖B (Fin.last L)‖
            = ∑ i : Fin L, (∏ j : Fin L, if j < i then ‖A j.castSucc‖ else 1) * ‖A i.castSucc - B i.castSucc‖ *
            ((∏ j : Fin L, if i < j then ‖B j.castSucc‖ else 1) * ‖B (Fin.last L)‖) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
