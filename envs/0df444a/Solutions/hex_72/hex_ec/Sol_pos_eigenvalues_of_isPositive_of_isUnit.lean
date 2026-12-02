-- Prove2me | solution 1 for pos_eigenvalues_of_isPositive_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:08.707159+00:00
-- url     : https://prove2.me/submissions/8f36771e-e783-4982-baf2-82e996ca900a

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
    (X : L ℋ) (hX : X.IsPositive) (hX_unit : IsUnit X) :
    ∀ i, 0 < hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i := by
  intro i
  have h_nn := hX.nonneg_eigenvalues (hn := rfl) i
  refine lt_of_le_of_ne h_nn (fun h => ?_)
  have h_eigvec := hX.isSymmetric.apply_eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i
  have h_ker : X (hX.isSymmetric.eigenvectorBasis rfl i) = 0 := by
    rw [h_eigvec]
    haveI : IsScalarTower ℝ ℂ ℋ := RestrictScalars.isScalarTower ℝ ℂ ℋ
    simp [← h, Algebra.algebraMap_eq_smul_one]
  have h_ne : hX.isSymmetric.eigenvectorBasis rfl i ≠ 0 :=
    (hX.isSymmetric.eigenvectorBasis rfl).toBasis.ne_zero i
  obtain ⟨u, hu⟩ := hX_unit
  have h_inj : Function.Injective X := by
    have : Function.LeftInverse (↑u⁻¹ : L ℋ) X := by
      intro x
      change (↑u⁻¹ * X) x = x
      rw [← hu, Units.inv_mul]
      rfl
    exact this.injective
  have h_ker' : X (hX.isSymmetric.eigenvectorBasis rfl i) = X 0 := by
    rw [h_ker, map_zero]
  exact absurd (h_inj h_ker') h_ne
