-- Prove2me | solution 1 for FermionModewise.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:46:12.268606+00:00
-- url     : https://prove2.me/submissions/a1deba34-cb85-412a-9841-4ae2b79bd07d

import Mathlib
import Definitions.hex_94.hex_a2.Def_FermionModewise_J2
import Definitions.hex_b6.hex_c7.Def_FermionModewise_williamson

open Matrix

open FermionModewise

namespace P2M_6cc3b91f

/-- Entry `((i,a),(j,b))` of equation (17), written out. -/
lemma entry_eq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (la : α → ℝ) (lb : β → ℝ)
    (K : Matrix (α × Fin 2) (β × Fin 2) ℝ)
    (h17 : williamson la * K + K * williamson lb = 0) (i : α) (j : β) (a b : Fin 2) :
    la i * J2 a 0 * K (i, 0) (j, b) + la i * J2 a 1 * K (i, 1) (j, b) +
      (K (i, a) (j, 0) * (lb j * J2 0 b) + K (i, a) (j, 1) * (lb j * J2 1 b)) = 0 := by
  have e := congrFun (congrFun h17 (i, a)) (j, b)
  simp only [Matrix.add_apply, Matrix.mul_apply, williamson, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.zero_apply,
    Fin.sum_univ_two, ite_add_ite, add_zero] at e
  simpa only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] using e

end P2M_6cc3b91f

open P2M_6cc3b91f in
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (la : α → ℝ) (lb : β → ℝ) (hla : ∀ i, 0 ≤ la i) (hlb : ∀ j, 0 ≤ lb j)
    (K : Matrix (α × Fin 2) (β × Fin 2) ℝ)
    (h17 : williamson la * K + K * williamson lb = 0) (i : α) (j : β) :
    la i • K.submatrix (fun x => (i, x)) (fun y => (j, y)) =
        lb j • (J2 * K.submatrix (fun x => (i, x)) (fun y => (j, y)) * J2) ∧
      (la i ≠ lb j → K.submatrix (fun x => (i, x)) (fun y => (j, y)) = 0) := by
  have e00 := entry_eq la lb K h17 i j 0 0
  have e01 := entry_eq la lb K h17 i j 0 1
  have e10 := entry_eq la lb K h17 i j 1 0
  have e11 := entry_eq la lb K h17 i j 1 1
  simp [J2] at e00 e01 e10 e11
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply,
      smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [J2] <;> linarith
  · intro hne
    have hd : la i ^ 2 - lb j ^ 2 ≠ 0 := by
      intro h
      apply hne
      have h1 : la i ^ 2 = lb j ^ 2 := by linarith
      exact (sq_eq_sq₀ (hla i) (hlb j)).mp h1
    have hp : (la i ^ 2 - lb j ^ 2) * K (i, 0) (j, 0) = 0 := by
      linear_combination la i * e10 + lb j * e01
    have hq : (la i ^ 2 - lb j ^ 2) * K (i, 0) (j, 1) = 0 := by
      linear_combination la i * e11 - lb j * e00
    have hr : (la i ^ 2 - lb j ^ 2) * K (i, 1) (j, 0) = 0 := by
      linear_combination (-la i) * e00 + lb j * e11
    have hs : (la i ^ 2 - lb j ^ 2) * K (i, 1) (j, 1) = 0 := by
      linear_combination (-la i) * e01 - lb j * e10
    have hp' := (mul_eq_zero.mp hp).resolve_left hd
    have hq' := (mul_eq_zero.mp hq).resolve_left hd
    have hr' := (mul_eq_zero.mp hr).resolve_left hd
    have hs' := (mul_eq_zero.mp hs).resolve_left hd
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply, hp', hq', hr', hs']

