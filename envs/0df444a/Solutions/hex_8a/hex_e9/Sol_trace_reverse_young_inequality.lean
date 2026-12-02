-- Prove2me | solution 1 for trace_reverse_young_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:01.622209+00:00
-- url     : https://prove2.me/submissions/c0175034-7a44-48e0-b5a4-af1304937aa7

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_25.hex_10.Thm_tr_eq_matrix_trace_orthonormal
import Theorems.hex_86.hex_75.Thm_matrix_trace_rpow_eq_sum_eigenvalues
import Theorems.hex_8a.hex_44.Thm_toMatrixOrthonormal_eq_diagonal_eigenvalues
import Theorems.hex_69.hex_ed.Thm_sum_rpow_eq_of_multiset_map_eq
import Theorems.hex_8b.hex_4c.Thm_trace_comp_eq_double_sum_eigen_overlap
import Theorems.hex_a0.hex_2b.Thm_weighted_reverse_young_overlap
import Theorems.hex_72.hex_ec.Thm_pos_eigenvalues_of_isPositive_of_isUnit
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
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] {r s : ℝ}
    (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1) (hrs : 1 / r + 1 / s = 1)
    (M N : L ℋ) (hM : M.IsPositive) (hM_unit : IsUnit M) (hN : N.IsPositive) :
    Tr (CFC.rpow M r) / r + Tr (CFC.rpow N s) / s ≤ Tr (M * N) := by
  let bM := hM.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  let bN := hN.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  have hdouble := trace_comp_eq_double_sum_eigen_overlap
    M N hM hN
  have hMpos :
      ∀ i : Fin (Module.finrank ℂ ℋ),
        0 < hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i :=
    pos_eigenvalues_of_isPositive_of_isUnit M hM hM_unit
  have hNnonneg :
      ∀ j : Fin (Module.finrank ℂ ℋ),
        0 ≤ hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j := by
    intro j
    exact hN.nonneg_eigenvalues (hn := rfl) j
  have hRevYoung :=
    weighted_reverse_young_overlap hr hs0 hs1 hrs bM bN
      (fun i => hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
      (fun j => hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
      hMpos hNnonneg
  have hbound_double_real :
      ((∑ i : Fin (Module.finrank ℂ ℋ),
            (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ r) / r : ℝ)
          + ((∑ j : Fin (Module.finrank ℂ ℋ),
            (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ s) / s : ℝ)
        ≤ (∑ j : Fin (Module.finrank ℂ ℋ),
          (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
                  * Complex.normSq (inner ℂ (bM i) (bN j)))) := by
    calc
      ((∑ i : Fin (Module.finrank ℂ ℋ),
            (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ r) / r : ℝ)
          + ((∑ j : Fin (Module.finrank ℂ ℋ),
            (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ s) / s : ℝ)
        ≤ ∑ i : Fin (Module.finrank ℂ ℋ), ∑ j : Fin (Module.finrank ℂ ℋ),
            (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
              * (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
              * ‖inner ℂ (bM i) (bN j)‖ ^ 2 := hRevYoung
      _ = ∑ j : Fin (Module.finrank ℂ ℋ), ∑ i : Fin (Module.finrank ℂ ℋ),
            (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
              * (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
              * ‖inner ℂ (bM i) (bN j)‖ ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin (Module.finrank ℂ ℋ),
          (hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                (hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i)
                  * Complex.normSq (inner ℂ (bM i) (bN j))) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Complex.normSq_eq_norm_sq, mul_assoc, mul_left_comm]
  have hbound_double_complex :
      Tr (CFC.rpow M r) / r +
          Tr (CFC.rpow N s) / s
        ≤ Tr (M ∘ₗ N) := by
    rw [hdouble]
    have htraceM := trace_rpow_eq_sum_eigenvalues_linear M hM r
    have htraceN := trace_rpow_eq_sum_eigenvalues_linear N hN s
    have htraceM' :
        Tr (CFC.rpow M r) =
          ∑ i : Fin (Module.finrank ℂ ℋ),
            (((hM.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) ^ r : ℝ) : ℂ) := by
      simpa using htraceM
    have htraceN' :
        Tr (CFC.rpow N s) =
          ∑ j : Fin (Module.finrank ℂ ℋ),
            (((hN.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j) ^ s : ℝ) : ℂ) := by
      simpa using htraceN
    rw [htraceM', htraceN']
    exact_mod_cast hbound_double_real
  exact hbound_double_complex
