-- Prove2me | solution 1 for Liu2026.tdown_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:35:06.851569+00:00
-- url     : https://prove2.me/submissions/56838ac9-f63d-4154-a819-c84a6030ac0c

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

theorem diag_no_anticlique (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) :
    ¬ IsAnticlique 2 (diagAlg n) P := by
  rintro ⟨hP, h⟩
  exact no_proj_F n P hP (fun a => h (F a) (F_mem n a))

theorem diag_opsys (n : ℕ) : IsOpSys (diagAlg n) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact Matrix.one_apply_ne hab
  · intro X hX a b hab
    simp [Matrix.conjTranspose_apply, hX b a (Ne.symm hab)]

theorem diag_finrank (n : ℕ) : Module.finrank ℂ (diagAlg n) = n := by
  let e : diagAlg n ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun X i => (X : Matrix (Fin n) (Fin n) ℂ) i i
      map_add' := by intro X Y; rfl
      map_smul' := by intro c X; rfl
      invFun := fun v => ⟨Matrix.diagonal v, by
        intro a b hab; exact Matrix.diagonal_apply_ne v hab⟩
      left_inv := by
        intro X
        apply Subtype.ext
        ext a b
        by_cases h : a = b
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h, X.2 a b h]
      right_inv := by intro v; funext i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem tdown_le_arch (n : ℕ) : Tdown n 1 ≤ n := by
  apply Nat.sInf_le
  exact ⟨diagAlg n, diag_opsys n, diag_finrank n, fun P => diag_no_anticlique n P⟩

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) : Tdown n 1 ≤ n := by
  apply Liu2026.tdown_le_arch <;> assumption
