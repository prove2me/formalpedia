-- Prove2me | solution 2 for Sublemma.MO.mo_279555
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:44:56.076957+00:00
-- url     : https://prove2.me/submissions/45dcb368-d470-4114-9f5a-365990ec7eac

import Mathlib
import Definitions.hex_ee.hex_9c.Def_Sublemma_Rem_mo_279555

set_option autoImplicit false

open Problem

open Problem

theorem solution : ∀ (K : Type*) [Field K],
    (∀ M : Matrix (Fin 2) (Fin 2) K, M*nilpotent K = nilpotent K*M ↔
      ∃! p : K × K, M = !![p.1,p.2;0,p.1]) ∧
    (∀ v : Fin 2 → K, (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a,0]) ∧
    (∀ v : Fin 2 → K, Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0,a]) ∧
    (!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro h
      have h₀ : M 1 0 = 0 := by
        have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, nilpotent] using h'
      have h₁ : M 0 0 = M 1 1 := by
        have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) h
        simpa [Matrix.mul_apply, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h₀, ← h₁]
      · intro p hp
        apply Prod.ext
        · have hp' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) hp
          simpa using hp'.symm
        · have hp' := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hp
          simpa using hp'.symm
    · rintro ⟨p, rfl, _⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h₀ : v 1 = 0 := by
        have h' := congrFun h 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨v 0, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [h₀]
      · intro a ha
        have ha' := congrFun ha 0
        simpa using ha'.symm
    · rintro ⟨a, rfl, _⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nilpotent]
  · intro v
    constructor
    · intro h
      have h₀ : v 0 = 0 := by
        have h' := congrFun h 1
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent] using h'
      refine ⟨v 1, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [h₀]
      · intro a ha
        have ha' := congrFun ha 1
        simpa using ha'.symm
    · rintro ⟨a, rfl, _⟩
      funext i
      fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, nilpotent]
  · norm_num [Matrix.det_fin_two]
