-- Prove2me | solution 1 for Liu2026.kraus_no_code
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:46:14.934479+00:00
-- url     : https://prove2.me/submissions/4cb2f17b-43ca-4ede-8d4e-4aa13e880aac

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem compF (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (a : Fin n) (i j : Fin 2) :
    (Qᴴ * F a * Q) i j = star (Q a i) * Q a j := by
  simp [F, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]

theorem diag_no_frame (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    ¬ ∀ a : Fin n, ∃ c : ℂ, Qᴴ * F a * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hzero : ∀ a, Q a 0 = 0 := by
    intro a
    obtain ⟨c, hc⟩ := h a
    have e00 := congrFun (congrFun hc 0) 0
    have e01 := congrFun (congrFun hc 0) 1
    have e11 := congrFun (congrFun hc 1) 1
    rw [compF] at e00 e01 e11
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e00 e11
    rw [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at e01
    rcases mul_eq_zero.mp e01 with h0 | h1
    · exact star_eq_zero.mp h0
    · rw [h1, mul_zero] at e11
      rw [← e11] at e00
      rcases mul_eq_zero.mp e00 with h2 | h2
      · exact star_eq_zero.mp h2
      · exact h2
  have h1 := congrFun (congrFun hQ 0) 0
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hzero] at h1

theorem sqrt2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt2c_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq, sqrt2c]

theorem kprod (b c : Fin 2) :
    (Ekr b)ᴴ * Ekr c = Matrix.diagonal (fun a => star (vrec a b) * vrec a c) := by
  unfold Ekr
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rfl

theorem Fdiag (a : Fin 4) : F a = Matrix.diagonal (Pi.single a 1) := by
  unfold F; rw [Matrix.diagonal_single]

theorem kF2 : F (2 : Fin 4) = (Ekr 0)ᴴ * Ekr 1 + (Ekr 1)ᴴ * Ekr 0 := by
  rw [kprod, kprod, Matrix.diagonal_add, Fdiag]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Fin.ext_iff]
  all_goals ring_nf
  rw [inv_pow, sqrt2c_sq]; norm_num

theorem kF3 : F (3 : Fin 4) = (-Complex.I) • ((Ekr 0)ᴴ * Ekr 1 - (Ekr 1)ᴴ * Ekr 0) := by
  rw [kprod, kprod, Matrix.diagonal_sub, ← Matrix.diagonal_smul, Fdiag]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Fin.ext_iff]
  all_goals (ring_nf; norm_num [sqrt2c_sq, Complex.I_sq])

theorem kF0 : F (0 : Fin 4) = (Ekr 0)ᴴ * Ekr 0 - (1 / 2 : ℂ) • (F 2 + F 3) := by
  rw [kprod, Fdiag, Fdiag, Fdiag, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Pi.single_apply, Fin.ext_iff] <;>
    ring_nf <;> norm_num [sqrt2c_sq, Complex.I_sq]

theorem kF1 : F (1 : Fin 4) = (Ekr 1)ᴴ * Ekr 1 - (1 / 2 : ℂ) • (F 2 + F 3) := by
  rw [kprod, Fdiag, Fdiag, Fdiag, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Pi.single_apply, Fin.ext_iff] <;>
    ring_nf <;> norm_num [sqrt2c_sq, Complex.I_sq]


theorem kraus_no_code_arch :
    ¬ ∃ Q : Matrix (Fin 4) (Fin 2) ℂ, IsFrame Q ∧
      ∀ b c : Fin 2, ∃ z : ℂ, Qᴴ * ((Ekr b)ᴴ * Ekr c) * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨Q, hQ, h⟩
  let S : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
    {X | ∃ z : ℂ, Qᴴ * X * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)}
  have hadd : ∀ X Y, X ∈ S → Y ∈ S → X + Y ∈ S := by
    rintro X Y ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_smul]⟩
  have hsub : ∀ X Y, X ∈ S → Y ∈ S → X - Y ∈ S := by
    rintro X Y ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x - y, by rw [Matrix.mul_sub, Matrix.sub_mul, hx, hy, sub_smul]⟩
  have hsmul : ∀ (r : ℂ) X, X ∈ S → r • X ∈ S := by
    rintro r X ⟨x, hx⟩
    exact ⟨r * x, by rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_smul]⟩
  have hM : ∀ b c : Fin 2, (Ekr b)ᴴ * Ekr c ∈ S := h
  have h2 : F (2 : Fin 4) ∈ S := by rw [kF2]; exact hadd _ _ (hM 0 1) (hM 1 0)
  have h3 : F (3 : Fin 4) ∈ S := by
    rw [kF3]; exact hsmul _ _ (hsub _ _ (hM 0 1) (hM 1 0))
  have h0 : F (0 : Fin 4) ∈ S := by
    rw [kF0]; exact hsub _ _ (hM 0 0) (hsmul _ _ (hadd _ _ h2 h3))
  have h1 : F (1 : Fin 4) ∈ S := by
    rw [kF1]; exact hsub _ _ (hM 1 1) (hsmul _ _ (hadd _ _ h2 h3))
  apply diag_no_frame 4 Q hQ
  intro a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution :
    ¬ ∃ Q : Matrix (Fin 4) (Fin 2) ℂ, IsFrame Q ∧
      ∀ b c : Fin 2, ∃ z : ℂ, Qᴴ * ((Ekr b)ᴴ * Ekr c) * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Liu2026.kraus_no_code_arch <;> assumption
