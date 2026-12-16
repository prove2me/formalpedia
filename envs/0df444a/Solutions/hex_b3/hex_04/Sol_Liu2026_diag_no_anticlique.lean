-- Prove2me | solution 1 for Liu2026.diag_no_anticlique
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:33:02.284967+00:00
-- url     : https://prove2.me/submissions/b5053060-1226-41e1-b183-b393340bbfd8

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

theorem F_mem (n : ℕ) (a : Fin n) : F a ∈ diagAlg n := by
  intro i j hij
  simp only [F, Matrix.single_apply]
  split_ifs with h
  · exact absurd (h.1.symm.trans h.2) hij
  · rfl

theorem diag_no_anticlique_arch (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsAnticlique 2 (diagAlg n) P := by
  rintro ⟨hP, h⟩
  exact no_proj_F n P hP (fun a => h (F a) (F_mem n a))

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsAnticlique 2 (diagAlg n) P := by
  apply Liu2026.diag_no_anticlique_arch <;> assumption
