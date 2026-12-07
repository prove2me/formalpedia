-- Prove2me | solution 1 for RealQT.proposition_A_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:16:20.659578+00:00
-- url     : https://prove2.me/submissions/01cd7e36-73f7-424f-b4e8-6d940b5b7e2d

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap

open scoped Kronecker Matrix ComplexOrder

open RealQT in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ A : Matrix ι ι ℂ, A.IsHermitian ↔ IsSpecialSymm (stdMap A)) ∧
    stdMap '' {A : Matrix ι ι ℂ | A.IsHermitian} =
      {X : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ | IsSpecialSymm X} := by
  have ent : ∀ (A : Matrix ι ι ℂ) a i b j, stdMap A (a, i) (b, j) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) a b * (A i j).re + J2 a b * (A i j).im := by
    intro A a i b j; simp [stdMap, I2, Matrix.kroneckerMap_apply]
  have comm : ∀ (X : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ),
      (J2 ⊗ₖ (1 : Matrix ι ι ℝ)) * X = X * (J2 ⊗ₖ (1 : Matrix ι ι ℝ)) ↔
      ∀ i j, X (0, i) (0, j) = X (1, i) (1, j) ∧ X (0, i) (1, j) = - X (1, i) (0, j) := by
    intro X
    constructor
    · intro h i j
      have h00 := congrFun (congrFun h (0, i)) (0, j)
      have h01 := congrFun (congrFun h (0, i)) (1, j)
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, J2,
        Matrix.kroneckerMap_apply, Matrix.one_apply] at h00 h01
      constructor <;> linarith
    · intro h
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, J2,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp <;> linarith [(h i j).1, (h i j).2]
  have p1 : ∀ A : Matrix ι ι ℂ, A.IsHermitian ↔ IsSpecialSymm (stdMap A) := by
    intro A
    unfold IsSpecialSymm
    rw [comm]
    constructor
    · intro hA
      refine ⟨?_, fun i j => ?_⟩
      · ext ⟨a, i⟩ ⟨b, j⟩
        have hij : A j i = star (A i j) := by
          rw [← Matrix.conjTranspose_apply, hA.eq]
        rw [Matrix.transpose_apply, ent, ent, hij]
        fin_cases a <;> fin_cases b <;> simp [J2, Matrix.one_apply]
      · simp [ent, J2]
    · rintro ⟨hs, -⟩
      ext i j
      have e00 := congrFun (congrFun hs (0, i)) (0, j)
      have e10 := congrFun (congrFun hs (1, i)) (0, j)
      rw [Matrix.transpose_apply, ent, ent] at e00 e10
      simp [J2] at e00 e10
      rw [Matrix.conjTranspose_apply]
      apply Complex.ext <;> simp <;> linarith
  refine ⟨p1, ?_⟩
  ext X
  constructor
  · rintro ⟨A, hA, rfl⟩; exact (p1 A).1 hA
  · intro hX
    have hc := (comm X).1 hX.2
    let A : Matrix ι ι ℂ := Matrix.of fun i j => (⟨X (0, i) (0, j), X (1, i) (0, j)⟩ : ℂ)
    have hstd : stdMap A = X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [ent]
      fin_cases a <;> fin_cases b <;> simp [A, J2] <;> linarith [(hc i j).1, (hc i j).2]
    refine ⟨A, ?_, hstd⟩
    show A.IsHermitian
    rw [p1, hstd]; exact hX
