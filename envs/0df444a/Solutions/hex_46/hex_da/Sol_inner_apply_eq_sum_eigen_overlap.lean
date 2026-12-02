-- Prove2me | solution 1 for inner_apply_eq_sum_eigen_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:08.23015+00:00
-- url     : https://prove2.me/submissions/2ff41125-3c62-4113-921b-a8ad21506582

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ℋ : Type u} [Qudit ℋ]
    (X : L ℋ) (hX : X.IsPositive)
    (bY : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ)
    (j : Fin (Module.finrank ℂ ℋ)) :
    inner ℂ (bY j) (X (bY j))
      = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * Complex.normSq (inner ℂ
                (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i) (bY j)) := by
  let bx := hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  calc
    inner ℂ (bY j) (X (bY j))
        = inner ℂ (bY j) (X (∑ i : Fin (Module.finrank ℂ ℋ), inner ℂ (bx i) (bY j) • bx i)) := by
      simp [bx.sum_repr']
    _ = inner ℂ (bY j) (∑ i : Fin (Module.finrank ℂ ℋ), inner ℂ (bx i) (bY j) • X (bx i)) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Module.finrank ℂ ℋ), inner ℂ (bY j) (inner ℂ (bx i) (bY j) • X (bx i)) := by
      simp
    _ = ∑ i : Fin (Module.finrank ℂ ℋ),
          inner ℂ (bx i) (bY j)
            * (((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
              * inner ℂ (bY j) (bx i)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hX.isSymmetric.apply_eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i]
      haveI : IsScalarTower ℝ ℂ ℋ := RestrictScalars.isScalarTower ℝ ℂ ℋ
      rw [inner_smul_right, inner_smul_right_eq_smul]
      congr 1
    _ = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * Complex.normSq (inner ℂ (bx i) (bY j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hconj : inner ℂ (bY j) (bx i) = (starRingEnd ℂ) (inner ℂ (bx i) (bY j)) := by
        simp
      rw [hconj, Complex.normSq_eq_conj_mul_self]
      ring
