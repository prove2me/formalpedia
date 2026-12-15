-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P12.example11_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:47:19.932568+00:00
-- url     : https://prove2.me/submissions/9569abd0-49c7-4452-ae16-53fbd49d20d3

import Definitions.hex_09.hex_7e.Def_QAlgorithms_Papers_Independent_Extend50_P12
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open Matrix QAlgorithms.Papers.Independent.Extend50.P12

lemma sum_fin1 {α : Type*} [Fintype α] (f : (Fin 1 → α) → ℂ) :
    ∑ a, f a = ∑ i, f ![i] := by
  let e : α ≃ (Fin 1 → α) :=
    { toFun := fun p => ![p]
      invFun := fun a => a 0
      left_inv := fun p => by simp
      right_inv := fun a => by funext i; fin_cases i; rfl }
  rw [← e.sum_comp]
  rfl

lemma jw13 {d : ℕ} (a : Fin 1 → Fin d) (y : Fin 3 → Fin d) :
    joinWords a y = ![a 0, y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

lemma perm4 {α : Type*} (f g : Fin 4 → α) : f = g ∘ (finRotate 4).symm ↔
    (f 0 = g 3 ∧ f 1 = g 0 ∧ f 2 = g 1 ∧ f 3 = g 2) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩; funext i; fin_cases i <;> assumption

lemma vec3 {d : ℕ} (x : Fin 3 → Fin d) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

theorem solution (d : ℕ) (hd : 0 < d) (alpha beta : Fin d) :
    let L := productInputContraction (r := 1) (m := 3)
      (transposeRegisterSet {3} (permutation d 4 (finRotate 4))) ![Matrix.single alpha beta (1 : ℂ)]
    L = rankOneThreeOutput alpha beta ∧
      L = reshuffleSites 2 0 (reshuffleSites 2 1
        (leadingInput 3 (by omega) (Matrix.single alpha beta (1 : ℂ)))) := by
  intro L
  have hL : L = rankOneThreeOutput alpha beta := by
    funext y z
    simp only [L, productInputContraction, transposeRegisterSet, permutation,
      QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, perm4, jw13, rankOneThreeOutput]
    rw [sum_fin1]
    simp_rw [sum_fin1]
    simp [Matrix.single_apply]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> simp_all
  refine ⟨hL, ?_⟩
  rw [hL]
  funext x y
  rw [vec3 x, vec3 y]
  simp [rankOneThreeOutput, reshuffleSites, leadingInput, embedLeading, tensorMatrices,
    Function.update_apply, Matrix.single_apply, Fin.forall_fin_succ]
  by_cases h1 : x 0 = alpha <;> by_cases h2 : x 2 = beta <;> by_cases h3 : x 1 = y 0 <;>
    by_cases h4 : y 1 = y 2 <;> simp [h1, h2, h3, h4, eq_comm (a := alpha), eq_comm (a := beta)]
