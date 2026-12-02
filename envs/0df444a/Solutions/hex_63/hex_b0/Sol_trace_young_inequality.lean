-- Prove2me | solution 1 for trace_young_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:59.725836+00:00
-- url     : https://prove2.me/submissions/622e1cb6-e543-46b1-aeda-8c9e728168ef

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_25.hex_10.Thm_tr_eq_matrix_trace_orthonormal
import Theorems.hex_86.hex_75.Thm_matrix_trace_rpow_eq_sum_eigenvalues
import Theorems.hex_8a.hex_44.Thm_toMatrixOrthonormal_eq_diagonal_eigenvalues
import Theorems.hex_69.hex_ed.Thm_sum_rpow_eq_of_multiset_map_eq
import Theorems.hex_f2.hex_36.Thm_weighted_young_overlap
import Theorems.hex_8b.hex_4c.Thm_trace_comp_eq_double_sum_eigen_overlap
import Theorems.hex_aa.hex_9e.Thm_toMatrixOrthonormal_rpow_of_nonneg
section
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
section ReverseYoung
end ReverseYoung
private lemma trace_rpow_eq_sum_eigenvalues_linear {ℋ : Type u} [Qudit ℋ]
    (X : L ℋ) (hX : X.IsPositive) (p : ℝ) :
    Tr (CFC.rpow X p) =
      ((∑ i : Fin (Module.finrank ℂ ℋ),
        hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i ^ p : ℝ) : ℂ) := by
  let bx := hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let eVals := hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl
  let M := LinearMap.toMatrixOrthonormal bx X
  have hMnonneg : 0 ≤ M := map_nonneg (LinearMap.toMatrixOrthonormal bx)
    ((LinearMap.nonneg_iff_isPositive X).2 hX)
  have hMherm : M.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hMnonneg).1
  have hrootsDiag :
      M.charpoly.roots = Multiset.map (RCLike.ofReal ∘ eVals) Finset.univ.val := by
    rw [show M = Matrix.diagonal (fun i => ((eVals i : ℝ) : ℂ)) by
      exact toMatrixOrthonormal_eq_diagonal_eigenvalues X hX,
      Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hrealMulti :
      Multiset.map hMherm.eigenvalues Finset.univ.val = Multiset.map eVals Finset.univ.val := by
    simpa [Function.comp_def] using congrArg (Multiset.map Complex.re)
      (hMherm.roots_charpoly_eq_eigenvalues.symm.trans hrootsDiag)
  have hsumPow := sum_rpow_eq_of_multiset_map_eq hMherm.eigenvalues eVals p hrealMulti
  rw [tr_eq_matrix_trace_orthonormal bx,
    toMatrixOrthonormal_rpow_of_nonneg bx X ((LinearMap.nonneg_iff_isPositive X).2 hX) p]
  calc
    Matrix.trace (CFC.rpow M p) = ∑ i, (((hMherm.eigenvalues i) ^ p : ℝ) : ℂ) :=
      matrix_trace_rpow_eq_sum_eigenvalues M hMherm hMnonneg p
    _ = ((∑ i, (eVals i) ^ p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, hsumPow]
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] {p q : ℝ} (hpq : p.HolderConjugate q)
    (X Y : L ℋ) (hX : X.IsPositive) (hY : Y.IsPositive) :
    Tr (X * Y) ≤ Tr (CFC.rpow X p) / p + Tr (CFC.rpow Y q) / q := by
  let bx := hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let bY := hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  have hdouble := trace_comp_eq_double_sum_eigen_overlap
    X Y hX hY
  have hYoung :=
    weighted_young_overlap hpq bx bY
      (fun i => hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
      (fun j => hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
      (fun i => hX.nonneg_eigenvalues
        (hn := (rfl : Module.finrank ℂ ℋ = Module.finrank ℂ ℋ)) i)
      (fun j => hY.nonneg_eigenvalues
        (hn := (rfl : Module.finrank ℂ ℋ = Module.finrank ℂ ℋ)) j)
  have hbound_double_real :
      (∑ j : Fin (Module.finrank ℂ ℋ),
          (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
                  * Complex.normSq (inner ℂ (bx i) (bY j))))
        ≤ ((∑ i : Fin (Module.finrank ℂ ℋ),
              (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ p) / p : ℝ)
            + ((∑ j : Fin (Module.finrank ℂ ℋ),
              (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ q) / q : ℝ) := by
    calc
      (∑ j : Fin (Module.finrank ℂ ℋ),
          (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
                  * Complex.normSq (inner ℂ (bx i) (bY j))))
          = ∑ i : Fin (Module.finrank ℂ ℋ), ∑ j : Fin (Module.finrank ℂ ℋ),
              (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
                * (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
                * ‖inner ℂ (bx i) (bY j)‖ ^ 2 := by
            rw [Finset.sum_comm]
            simp [Finset.mul_sum, Complex.normSq_eq_norm_sq, mul_assoc, mul_left_comm]
      _ ≤ ((∑ i : Fin (Module.finrank ℂ ℋ),
              (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ p) / p : ℝ)
            + ((∑ j : Fin (Module.finrank ℂ ℋ),
              (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ q) / q : ℝ) := hYoung
  have htraceX := trace_rpow_eq_sum_eigenvalues_linear X hX p
  have htraceY := trace_rpow_eq_sum_eigenvalues_linear Y hY q
  calc
    Tr (X ∘ₗ Y)
      ≤ ((((∑ i : Fin (Module.finrank ℂ ℋ),
              (hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ p) / p : ℝ)
            + ((∑ j : Fin (Module.finrank ℂ ℋ),
              (hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ q) / q : ℝ)) : ℂ) :=
      by rw [hdouble]; exact_mod_cast hbound_double_real
    _ = Tr (CFC.rpow X p) / p +
        Tr (CFC.rpow Y q) / q := by
      rw [htraceX, htraceY]
      push_cast
      rfl
