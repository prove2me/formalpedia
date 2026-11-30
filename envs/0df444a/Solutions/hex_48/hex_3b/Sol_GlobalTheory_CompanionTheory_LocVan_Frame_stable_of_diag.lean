-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Frame.stable_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:24:14.038694+00:00
-- url     : https://prove2.me/submissions/ead24980-2d50-4a75-9508-492ee0e732d9

import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame

section
open Polynomial
variable {n : ℕ}

theorem aux_poly (A P : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ) (hA : A * P = P * Matrix.diagonal l) (p : ℂ[X]) :
    (aeval A p) * P = P * Matrix.diagonal (fun i => p.eval (l i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    simp only [eval_C]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, Matrix.add_mul, hp, hq, ← Matrix.mul_add, Matrix.diagonal_add]
    simp only [eval_add]
  | monomial k a ih =>
    have e : (C a * X ^ (k+1) : ℂ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul, aeval_X, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    simp only [eval_mul, eval_X, eval_pow]

theorem aux_inv (A : Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W)
    (p : ℂ[X]) : ∀ x ∈ W, (aeval A p) *ᵥ x ∈ W := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x hx
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact W.smul_mem _ hx
  | add p q hp hq =>
    intro x hx
    rw [map_add, Matrix.add_mulVec]; exact W.add_mem (hp x hx) (hq x hx)
  | monomial k a ih =>
    intro x hx
    have e : (C a * X ^ (k+1) : ℂ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul, aeval_X, ← Matrix.mulVec_mulVec]
    exact ih _ (hW x hx)

theorem aux_diag (A B : Matrix (Fin n) (Fin n) ℂ) (P : GL (Fin n) ℂ) (l a : Fin n → ℂ)
    (hl : Function.Injective l) (hA : A * P.val = P.val * Matrix.diagonal l)
    (hB : B * P.val = P.val * Matrix.diagonal a)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W) : ∀ x ∈ W, B *ᵥ x ∈ W := by
  intro x hx
  set p := Lagrange.interpolate Finset.univ l a with hp
  have ev : (fun i => p.eval (l i)) = a := by
    funext i
    exact Lagrange.eval_interpolate_at_node a hl.injOn (Finset.mem_univ i)
  have h1 := aux_poly A P.val l hA p
  rw [ev, ← hB] at h1
  have h2 : aeval A p = B := by
    have := congrArg (· * (P⁻¹ : GL (Fin n) ℂ).val) h1
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using this
  rw [← h2]
  exact aux_inv A W hW p x hx
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}
theorem _root_.solution (A B : Matrix (Fin n) (Fin n) ℂ) (P : GL (Fin n) ℂ) (l a : Fin n → ℂ)
    (hl : Function.Injective l) (hA : A * P.val = P.val * Matrix.diagonal l)
    (hB : B * P.val = P.val * Matrix.diagonal a)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W) {x : Fin n → ℂ} (hx : x ∈ W) :
    B *ᵥ x ∈ W  := by
  exact aux_diag A B P l a hl hA hB W hW x hx

