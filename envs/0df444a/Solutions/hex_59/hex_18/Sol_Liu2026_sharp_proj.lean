-- Prove2me | solution 1 for Liu2026.sharp_proj
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:31:08.235484+00:00
-- url     : https://prove2.me/submissions/318dfdb3-0c59-44ac-86f9-1f9a45a3fdc4

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem sum_F (n : ℕ) : ∑ a : Fin n, F a = 1 := by
  ext i j
  simp only [F, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem F_herm (n : ℕ) (a : Fin n) : (F a).IsHermitian := by
  unfold Matrix.IsHermitian F
  rw [conjTranspose_single, star_one]

/-- The key fact behind Proposition 3 in projection form. -/
theorem no_proj_F (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (hP : IsRankProj 2 P)
    (h : ∀ a : Fin n, ∃ c : ℂ, P * F a * P = c • P) : False := by
  obtain ⟨-, hPP, hr⟩ := hP
  choose c hc using h
  have hsum : P = (∑ a, c a) • P := by
    calc P = P * (∑ a, F a) * P := by rw [sum_F, Matrix.mul_one, hPP]
      _ = ∑ a, P * F a * P := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = (∑ a, c a) • P := by rw [Finset.sum_smul]; exact Finset.sum_congr rfl (fun a _ => hc a)
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Matrix.rank_zero] at hr; exact absurd hr (by norm_num)
  have hne : ∃ a, c a ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero (fun a _ => hall a), zero_smul] at hsum
    exact hP0 hsum
  obtain ⟨a, ha⟩ := hne
  have hPa : P = ((c a)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * (P * F a * P) := by
    rw [hc a, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hFa : (F a).rank ≤ 1 := by
    unfold F
    rw [← Matrix.diagonal_single, Matrix.rank_diagonal]
    rw [Fintype.card_le_one_iff]
    intro x y
    have hx := x.2; have hy := y.2
    simp only [ne_eq, Pi.single_apply] at hx hy
    apply Subtype.ext
    by_cases h1 : (x : Fin n) = a
    · by_cases h2 : (y : Fin n) = a
      · rw [h1, h2]
      · simp [h2] at hy
    · simp [h1] at hx
  have hle : P.rank ≤ 1 := by
    calc P.rank = (((c a)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * (P * F a * P)).rank := by
          rw [← hPa]
      _ ≤ (P * F a * P).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (P * F a).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (F a).rank := Matrix.rank_mul_le_right _ _
      _ ≤ 1 := hFa
  omega

theorem sharp_proj_arch (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, IsRankProj 2 P ∧ ∀ j, PScalar P (A j) := by
  refine ⟨fun j => F (Fin.castSucc j), fun j => F_herm _ _, ?_⟩
  rintro ⟨P, hP, h⟩
  choose c hc using h
  apply no_proj_F (m + 1) P hP
  have hlast : F (Fin.last m) = 1 - ∑ j : Fin m, F (Fin.castSucc j) := by
    rw [← sum_F, Fin.sum_univ_castSucc]; abel
  intro a
  refine Fin.lastCases ?_ (fun j => ⟨c j, hc j⟩) a
  refine ⟨1 - ∑ j, (c j : ℂ), ?_⟩
  rw [hlast, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP.2.1, Matrix.mul_sum,
    Matrix.sum_mul]
  simp only [hc, Finset.sum_smul, sub_smul, one_smul]


end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (m : ℕ) :
    ∃ A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, (A j).IsHermitian) ∧
      ¬ ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, IsRankProj 2 P ∧ ∀ j, PScalar P (A j) := by
  apply Liu2026.sharp_proj_arch <;> assumption
