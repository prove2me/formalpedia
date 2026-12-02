-- Prove2me | solution 1 for toMatrixOrthonormal_eq_diagonal_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:28.154819+00:00
-- url     : https://prove2.me/submissions/17d02a3b-d4eb-4258-afc9-a3465014e0d8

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
    (X : L ℋ) (hX : X.IsPositive) :
    LinearMap.toMatrixOrthonormal (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl) X
      = Matrix.diagonal (fun i =>
          (((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) : ℝ) : ℂ)) := by
  let bx := hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [LinearMap.toMatrixOrthonormal_apply_apply,
      hX.isSymmetric.apply_eigenvectorBasis, Matrix.diagonal_apply_eq]
    haveI : IsScalarTower ℝ ℂ ℋ := RestrictScalars.isScalarTower ℝ ℂ ℋ
    rw [inner_smul_right_eq_smul, inner_self_eq_one_of_norm_eq_one (bx.norm_eq_one i),
      Algebra.smul_def, mul_one]
    exact Algebra.algebraMap_self_apply _
  · simp [LinearMap.toMatrixOrthonormal_apply_apply, hij,
      hX.isSymmetric.apply_eigenvectorBasis]
