-- Prove2me | solution 1 for CoverModular.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:05.841992+00:00
-- url     : https://prove2.me/submissions/7db58585-afe4-415b-8d64-fc0e01d83012

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_d8.hex_35.Def_CoverModular_Supplement_h
import Definitions.hex_21.hex_b5.Def_CoverModular_Supplement_colSparsity
import Definitions.hex_7b.hex_9c.Def_CoverModular_Supplement_IsOptimalPrimal
import Definitions.hex_3b.hex_c5.Def_CoverModular_Supplement_IsDualFeasible
import Definitions.hex_f1.hex_eb.Def_CoverModular_Supplement_alphaBar
import Definitions.hex_a1.hex_8e.Def_CoverModular_Supplement_IsOptimalAux

open scoped BigOperators

namespace CoverModular.Supplement

lemma zero_feasible {U : Type*} [DecidableEq U] {n m : ℕ}
    (a : Fin m → Fin n → ℕ) (b : Fin m → ℝ) (J : U → Finset (Fin n))
    (hb : ∀ i, 0 < b i) (A : Finset U) :
    Feasible a b J A (fun _ => (0 : ℝ)) := by
  constructor
  · intro i
    simpa using (hb i).le
  · constructor
    · intro j hj
      rfl
    · intro j
      norm_num

lemma objective_le_sum_b_mul_of_dual {U : Type*} [DecidableEq U] {n m : ℕ}
    (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (J : U → Finset (Fin n)) {A : Finset U} {z : Fin m → ℝ}
    (hz : IsDualFeasible a p J A z) {y : Fin n → ℝ}
    (hy : Feasible a b J A y) :
    objective p y ≤ ∑ i, b i * z i := by
  classical
  calc
    objective p y = ∑ j, p j * y j := rfl
    _ ≤ ∑ j, (∑ i, (a i j : ℝ) * z i) * y j := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hyj : j ∈ jUnion J A
      · exact mul_le_mul_of_nonneg_right (hz.2 j hyj) (hy.2.2 j)
      · rw [hy.2.1 j hyj]
        simp
    _ = ∑ j, ∑ i, ((a i j : ℝ) * z i) * y j := by
      simp_rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, ((a i j : ℝ) * z i) * y j := by
      rw [Finset.sum_comm]
    _ = ∑ i, z i * ∑ j, (a i j : ℝ) * y j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ ∑ i, z i * b i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hy.1 i) (hz.1 i)
    _ = ∑ i, b i * z i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

lemma h_le_sum_b_mul_of_dual {U : Type*} [DecidableEq U] {n m : ℕ}
    (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (J : U → Finset (Fin n)) (hb : ∀ i, 0 < b i)
    (A : Finset U) (z : Fin m → ℝ) (hz : IsDualFeasible a p J A z) :
    h a p b J A ≤ ∑ i, b i * z i := by
  classical
  unfold h
  apply csSup_le
  · exact ⟨objective p (fun _ => 0), ⟨fun _ => 0, zero_feasible a b J hb A, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact objective_le_sum_b_mul_of_dual a p b J hz hy

lemma h_eq_objective_of_optimal {U : Type*} [DecidableEq U] {n m : ℕ}
    (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (J : U → Finset (Fin n)) {A : Finset U} {x : Fin n → ℝ}
    (hx : IsOptimalPrimal a p b J A x) :
    h a p b J A = objective p x := by
  classical
  unfold h
  apply le_antisymm
  · apply csSup_le
    · exact ⟨objective p x, ⟨x, hx.1, rfl⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hx.2 y hy
  · apply le_csSup
    · exact ⟨objective p x, by
        rintro _ ⟨y, hy, rfl⟩
        exact hx.2 y hy⟩
    · exact ⟨x, hx.1, rfl⟩

lemma sum_b_alphaBar_le_colSparsity_mul_objective {U : Type*} [DecidableEq U]
    {n m : ℕ} (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (J : U → Finset (Fin n)) (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 < b i)
    {S : Finset U} {x : Fin n → ℝ} (hx : Feasible a b J S x) :
    ∑ i, b i * alphaBar a p b x i ≤ (colSparsity a : ℝ) * objective p x := by
  classical
  calc
    ∑ i, b i * alphaBar a p b x i
        = ∑ i, ∑ j, p j * (a i j : ℝ) * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [alphaBar]
      field_simp [ne_of_gt (hb i)]
    _ = ∑ j, ∑ i, p j * (a i j : ℝ) * x j := by
      rw [Finset.sum_comm]
    _ = ∑ j, p j * x j * (∑ i, (a i j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ j, p j * x j * (colSparsity a : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast (show (∑ i, a i j) ≤ colSparsity a by
          rw [colSparsity]
          exact Finset.le_sup (s := Finset.univ) (f := fun j => ∑ i, a i j)
            (Finset.mem_univ j))
      · exact mul_nonneg (hp j) (hx.2.2 j)
    _ = (colSparsity a : ℝ) * objective p x := by
      unfold objective
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

end CoverModular.Supplement

open CoverModular.Supplement

theorem solution {U : Type*} [DecidableEq U] {m n : ℕ}
    (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (J : U → Finset (Fin n)) (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 < b i)
    (S T : Finset U) (xS : Fin n → ℝ) (hxS : IsOptimalPrimal a p b J S xS)
    (α : U → Fin m → ℝ)
    (hα : ∀ k ∈ S ∪ T, IsOptimalAux a p b J (alphaBar a p b xS) k (α k)) :
    IsDualFeasible a p J (S ∪ T)
        (fun i => alphaBar a p b xS i + ∑ k ∈ S ∪ T, α k i) ∧
      h a p b J (S ∪ T) ≤
        (colSparsity a : ℝ) * h a p b J S +
          ∑ k ∈ S ∪ T, ∑ i, b i * α k i := by
  classical
  let A : Finset U := S ∪ T
  let Z : Fin m → ℝ := fun i => alphaBar a p b xS i + ∑ k ∈ A, α k i

  have hS_eq : h a p b J S = objective p xS :=
    h_eq_objective_of_optimal a p b J hxS

  have hcolbar :
      ∑ i, b i * alphaBar a p b xS i ≤
        (colSparsity a : ℝ) * h a p b J S := by
    calc
      ∑ i, b i * alphaBar a p b xS i
          ≤ (colSparsity a : ℝ) * objective p xS :=
        sum_b_alphaBar_le_colSparsity_mul_objective a p b J hp hb hxS.1
      _ = (colSparsity a : ℝ) * h a p b J S := by
        rw [hS_eq]

  have hZ : IsDualFeasible a p J A Z := by
    constructor
    · intro i
      dsimp [Z]
      apply add_nonneg
      · rw [alphaBar]
        apply div_nonneg
        · apply Finset.sum_nonneg
          intro j hj
          exact mul_nonneg
            (mul_nonneg (hp j) (by positivity))
            (hxS.1.2.2 j)
        · exact (hb i).le
      · apply Finset.sum_nonneg
        intro k hk
        exact (hα k (by simpa [A] using hk)).1.1 i
    · intro j hj
      simp [jUnion] at hj
      rcases hj with ⟨k, hkA, hjk⟩
      let ab : ℝ := ∑ i, (a i j : ℝ) * alphaBar a p b xS i
      let termk : ℝ := ∑ i, (a i j : ℝ) * α k i
      let full : ℝ := ∑ l ∈ A, ∑ i, (a i j : ℝ) * α l i
      have hkST : k ∈ S ∪ T := by simpa [A] using hkA
      have hkfeas : IsFeasibleAux a p J (alphaBar a p b xS) k (α k) :=
        (hα k hkST).1
      have hkineq : p j - ab ≤ termk := by
        dsimp [ab, termk]
        exact hkfeas.2 j hjk
      calc
        p j ≤ ab + termk := by linarith
        _ ≤ ab + full := by
          apply add_le_add le_rfl
          dsimp [termk, full]
          apply Finset.single_le_sum (s := A)
            (f := fun l : U => ∑ i, (a i j : ℝ) * α l i)
          · intro l hl
            apply Finset.sum_nonneg
            intro i hi
            exact mul_nonneg (by positivity)
              ((hα l (by simpa [A] using hl)).1.1 i)
          · exact hkA
        _ = ∑ i, (a i j : ℝ) * Z i := by
          dsimp [Z, ab, full, termk]
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_comm

  constructor
  · simpa [A, Z] using hZ
  · have hweak : h a p b J A ≤ ∑ i, b i * Z i :=
      h_le_sum_b_mul_of_dual a p b J hb A Z hZ
    have hsumZ :
        ∑ i, b i * Z i =
          ∑ i, b i * alphaBar a p b xS i +
            ∑ k ∈ A, ∑ i, b i * α k i := by
      dsimp [Z]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    calc
      h a p b J A
          ≤ ∑ i, b i * Z i := hweak
      _ = ∑ i, b i * alphaBar a p b xS i +
            ∑ k ∈ A, ∑ i, b i * α k i := hsumZ
      _ ≤ (colSparsity a : ℝ) * h a p b J S +
            ∑ k ∈ A, ∑ i, b i * α k i := by
        exact add_le_add hcolbar le_rfl
      _ = (colSparsity a : ℝ) * h a p b J S +
            ∑ k ∈ S ∪ T, ∑ i, b i * α k i := by
        simp [A]

#print axioms solution
