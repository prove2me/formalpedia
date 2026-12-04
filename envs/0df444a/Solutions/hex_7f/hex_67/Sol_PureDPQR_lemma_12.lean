-- Prove2me | solution 1 for PureDPQR.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:40:34.269224+00:00
-- url     : https://prove2.me/submissions/7bd678da-b241-4832-a911-ee93eb2d6a07

import Mathlib
import Definitions.hex_f6.hex_a6.Def_PureDPQR_tvDist

open PureDPQR

lemma lemma12_offdiag {Y : Type*} [Fintype Y] [DecidableEq Y] (μ : Y × Y → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : Y × Y => z.1 ≠ z.2), μ z =
      ∑ x, (∑ y, μ (x, y) - μ (x, x)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : ∀ y, μ (x, y) = (if x ≠ y then μ (x, y) else 0) + (if x = y then μ (x, y) else 0) := by
    intro y; by_cases hxy : x = y <;> simp [hxy]
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma lemma12_tv {Y : Type*} [Fintype Y] (P Q : Y → ℝ) (hP : IsPMF P) (hQ : IsPMF Q) :
    tvDist P Q = 1 - ∑ x, min (P x) (Q x) := by
  have h : ∀ x, |P x - Q x| = P x + Q x - 2 * min (P x) (Q x) := by
    intro x
    rw [← max_sub_min_eq_abs]
    rw [min_comm, max_comm]
    linarith [min_add_max (P x) (Q x)]
  unfold tvDist
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hP.2, hQ.2, ← Finset.mul_sum]
  ring

theorem solution {Y : Type*} [Fintype Y] [DecidableEq Y] (P Q : Y → ℝ) (hP : PureDPQR.IsPMF P)
    (hQ : PureDPQR.IsPMF Q) :
    (∀ μ : Y × Y → ℝ, PureDPQR.IsCoupling P Q μ →
        PureDPQR.tvDist P Q ≤ ∑ z ∈ Finset.univ.filter (fun z : Y × Y => z.1 ≠ z.2), μ z) ∧
      ∃ μ : Y × Y → ℝ, PureDPQR.IsCoupling P Q μ ∧
        PureDPQR.tvDist P Q = ∑ z ∈ Finset.univ.filter (fun z : Y × Y => z.1 ≠ z.2), μ z := by
  rw [lemma12_tv P Q hP hQ]
  constructor
  · rintro μ ⟨hμ0, hμP, hμQ⟩
    rw [lemma12_offdiag, Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x _ => hμP x), hP.2]
    have hd : ∀ x, μ (x, x) ≤ min (P x) (Q x) := by
      intro x
      refine le_min ?_ ?_
      · rw [← hμP x]
        exact Finset.single_le_sum (f := fun y => μ (x, y)) (fun y _ => hμ0 _)
          (Finset.mem_univ x)
      · rw [← hμQ x]
        exact Finset.single_le_sum (f := fun y => μ (y, x)) (fun y _ => hμ0 _)
          (Finset.mem_univ x)
    linarith [Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hd x)]
  · set m : Y → ℝ := fun x => min (P x) (Q x) with hm
    set t : ℝ := ∑ x, (P x - m x) with ht
    have hPm : ∀ x, 0 ≤ P x - m x := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hQm : ∀ x, 0 ≤ Q x - m x := fun x => sub_nonneg.mpr (min_le_right _ _)
    have htQ : ∑ x, (Q x - m x) = t := by
      rw [ht, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hP.2, hQ.2]
    have ht0 : 0 ≤ t := Finset.sum_nonneg (fun x _ => hPm x)
    have hprod : ∀ x, (P x - m x) * (Q x - m x) = 0 := by
      intro x
      rcases min_choice (P x) (Q x) with h | h <;> simp [hm, h]
    -- (a - m) * t / t = a - m whenever the a - m are nonnegative and sum to t
    have hcancel : ∀ (a : Y → ℝ), (∀ x, 0 ≤ a x - m x) → ∑ x, (a x - m x) = t →
        ∀ x, (a x - m x) * t / t = a x - m x := by
      intro a ha hsum x
      by_cases h : t = 0
      · have : a x - m x = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => ha x)).mp (hsum.trans h) x
            (Finset.mem_univ x)
          exact this
        rw [this]; simp
      · field_simp
    refine ⟨fun z => (if z.1 = z.2 then m z.1 else 0) + (P z.1 - m z.1) * (Q z.2 - m z.2) / t,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨x, y⟩
      have hm0 : 0 ≤ m x := le_min (hP.1 x) (hQ.1 x)
      have : 0 ≤ (P x - m x) * (Q y - m y) / t :=
        div_nonneg (mul_nonneg (hPm x) (hQm y)) ht0
      dsimp only
      split_ifs <;> linarith
    · intro x
      simp only
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x),
        ← Finset.sum_div, ← Finset.mul_sum, htQ, hcancel P hPm rfl x]
      ring
    · intro y
      simp only
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ y),
        ← Finset.sum_div, ← Finset.sum_mul, ← ht, mul_comm, hcancel Q hQm htQ y]
      ring
    · rw [lemma12_offdiag]
      simp only [if_true]
      have : ∀ x, ∑ y, ((if x = y then m x else 0) + (P x - m x) * (Q y - m y) / t) -
          (m x + (P x - m x) * (Q x - m x) / t) = P x - m x := by
        intro x
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x),
          ← Finset.sum_div, ← Finset.mul_sum, htQ, hcancel P hPm rfl x, hprod x]
        ring
      rw [Finset.sum_congr rfl (fun x _ => this x), ← ht, ht, Finset.sum_sub_distrib, hP.2]
