-- Prove2me | solution 1 for Sublemma.MO.mo_279555
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:17:45.009738+00:00
-- url     : https://prove2.me/submissions/15c8258b-1d5c-4ff0-816f-7be807f6fef7

import Mathlib
import Definitions.hex_ee.hex_9c.Def_Sublemma_Rem_mo_279555

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

namespace MO279555

variable (K : Type*) [Field K]

theorem commute_iff (M : Matrix (Fin 2) (Fin 2) K) :
    M * nilpotent K = nilpotent K * M ↔ ∃! p : K × K, M = !![p.1,p.2;0,p.1] := by
  constructor
  · intro h
    have h10 : M 1 0 = 0 := by
      have := congrFun (congrFun h 1) 1
      simpa [nilpotent, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h00 : M 0 0 = M 1 1 := by
      have := congrFun (congrFun h 0) 1
      simpa [nilpotent, Matrix.mul_apply, Fin.sum_univ_two] using this
    refine ⟨(M 0 0, M 0 1), ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h00]
    · rintro ⟨q1, q2⟩ hq
      have e1 : M 0 0 = q1 := by rw [hq]; simp
      have e2 : M 0 1 = q2 := by rw [hq]; simp
      simp [Prod.ext_iff, e1, e2]
  · rintro ⟨⟨p1, p2⟩, hp, -⟩
    subst hp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem ker_iff (v : Fin 2 → K) :
    (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a,0] := by
  constructor
  · intro h
    have h1 : v 1 = 0 := by
      have := congrFun h 0
      simpa [nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    refine ⟨v 0, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [h1]
    · intro a ha
      have : v 0 = a := by rw [ha]; simp
      exact this.symm
  · rintro ⟨a, ha, -⟩
    subst ha
    funext i
    fin_cases i <;>
      simp [nilpotent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem coker_iff (v : Fin 2 → K) :
    Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0,a] := by
  constructor
  · intro h
    have h0 : v 0 = 0 := by
      have := congrFun h 1
      simpa [nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
    refine ⟨v 1, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [h0]
    · intro a ha
      have : v 1 = a := by rw [ha]; simp
      exact this.symm
  · rintro ⟨a, ha, -⟩
    subst ha
    funext j
    fin_cases j <;>
      simp [nilpotent, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end MO279555

theorem solution : ∀ (K : Type*) [Field K],
    (∀ M : Matrix (Fin 2) (Fin 2) K, M*nilpotent K = nilpotent K*M ↔
      ∃! p : K × K, M = !![p.1,p.2;0,p.1]) ∧
    (∀ v : Fin 2 → K, (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a,0]) ∧
    (∀ v : Fin 2 → K, Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0,a]) ∧
    (!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  intro K _
  exact ⟨MO279555.commute_iff K, MO279555.ker_iff K, MO279555.coker_iff K, by decide⟩
