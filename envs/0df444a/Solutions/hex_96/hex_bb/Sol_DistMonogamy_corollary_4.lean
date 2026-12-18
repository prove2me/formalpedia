-- Prove2me | solution 1 for DistMonogamy.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:06.406513+00:00
-- url     : https://prove2.me/submissions/0c3cd82c-a4d8-49c3-a4b6-608e9156307a

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
import Theorems.hex_13.hex_9a.Thm_DistMonogamy_lemma_3

set_option autoImplicit false

open Matrix MatrixMap
open scoped Kronecker ComplexOrder

namespace DistMonogamy
namespace C4

lemma kron_id_left_apply {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

/-- `(p,q)`-extendibility is invariant under relabelling both systems by bijections. -/
theorem reindex (p q : ℕ) {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    (eA : A' ≃ A) (eB : B' ≃ B) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : PQExtendible p q ρ) :
    PQExtendible p q (ρ.submatrix (Prod.map eA eB) (Prod.map eA eB)) := by
  classical
  obtain ⟨m, σ, hσ, hS⟩ := hρ
  let F : A' × ((i : Fin (p + q)) → Fin (m i)) ≃ A × ((i : Fin (p + q)) → Fin (m i)) :=
    eA.prodCongr (Equiv.refl _)
  refine ⟨m, σ.submatrix F F, ⟨?_, ?_⟩, ?_⟩
  · rw [posSemidef_submatrix_equiv]
    exact hσ.1
  · rw [← hσ.2]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv F _ _ (fun _ => rfl)
  · intro S hScard
    obtain ⟨R, hR, hRρ⟩ := hS S hScard
    refine ⟨(MatrixMap.submatrix ℂ eB) ∘ₗ R, ⟨?_, ?_⟩, ?_⟩
    · exact MatrixMap.IsCompletelyPositive.comp hR.1 (IsCompletelyPositive.submatrix (R := ℂ) eB)
    · apply IsTracePreserving.comp hR.2
      intro X
      simp only [MatrixMap.submatrix_apply, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Fintype.sum_equiv eB _ _ (fun _ => rfl)
    · ext ⟨a, b⟩ ⟨a', b'⟩
      rw [kron_id_left_apply]
      have h := congrFun (congrFun hRρ (eA a, eB b)) (eA a', eB b')
      rw [kron_id_left_apply] at h
      simp only [Matrix.submatrix_apply, Prod.map]
      rw [← h]
      rfl

/-- the trivial one-dimensional state `ρ^{⊗0}` is `(p,q)`-extendible -/
theorem zero_case (p q : ℕ) {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : PQExtendible p q (tensorPowState ρ 0) := by
  classical
  refine ⟨fun _ => 1, fun _ _ => 1, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (fun _ _ => (1 : ℂ) : Matrix ((Fin 0 → A) × ((i : Fin (p + q)) → Fin 1))
        ((Fin 0 → A) × ((i : Fin (p + q)) → Fin 1)) ℂ) =
        vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => (1 : ℂ))) := by
      ext x y
      simp [vecMulVec]
    rw [h1]
    exact posSemidef_vecMulVec_self_star _
  · haveI : Unique ((Fin 0 → A) × ((i : Fin (p + q)) → Fin 1)) :=
      { default := (default, default)
        uniq := fun x => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_unique]
  · intro S _
    refine ⟨MatrixMap.submatrix ℂ (fun _ => default),
      ⟨IsCompletelyPositive.submatrix (R := ℂ) _, ?_⟩, ?_⟩
    · intro X
      simp only [MatrixMap.submatrix_apply, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      rw [Fintype.sum_unique, Fintype.sum_unique]
    · ext ⟨a, b⟩ ⟨a', b'⟩
      rw [kron_id_left_apply, Fintype.sum_unique, Fintype.sum_unique]
      have hm : marginal S (fun _ _ => (1 : ℂ) : Matrix ((Fin 0 → A) × ((i : Fin (p + q)) → Fin 1))
          ((Fin 0 → A) × ((i : Fin (p + q)) → Fin 1)) ℂ) (a, default) (a', default) = 1 := by
        simp only [marginal]
        rw [Fintype.sum_unique]
      rw [hm]
      simp [tensorPowState, Matrix.single_apply]

/-- `Fin (n+1) → A ≃ A × (Fin n → A)` -/
def consE (A : Type*) (n : ℕ) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    ext <;> simp

lemma tensorPow_succ {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    tensorPowState ρ (n + 1) =
      (tensorStates ρ (tensorPowState ρ n)).submatrix (Prod.map (consE A n) (consE B n))
        (Prod.map (consE A n) (consE B n)) := by
  ext x y
  simp only [tensorPowState, tensorStates, Matrix.submatrix_apply, Prod.map, consE,
    Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]

theorem main (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : PQExtendible p q ρ) (n : ℕ) :
    PQExtendible p q (tensorPowState ρ n) := by
  classical
  induction n with
  | zero => exact zero_case p q ρ
  | succ n ih =>
    rw [tensorPow_succ]
    exact reindex p q (consE A n) (consE B n) _
      (lemma_3 p q hq hqp ρ (tensorPowState ρ n) hρ ih)

end C4
end DistMonogamy

open DistMonogamy

theorem solution (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : PQExtendible p q ρ) (n : ℕ) :
    PQExtendible p q (tensorPowState ρ n) :=
  C4.main p q hq hqp ρ hρ n
