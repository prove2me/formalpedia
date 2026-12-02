-- Prove2me | solution 1 for trace_comp_eq_sum_eigen_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:03.256164+00:00
-- url     : https://prove2.me/submissions/f309b8b5-b1b2-4856-926b-1d4656471c72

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
theorem _root_.solution {ℋ : Type u} [Qudit ℋ] (X Y : L ℋ) (hY : Y.IsPositive) :
    Tr (X ∘ₗ Y)
      = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * inner ℂ
                (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)
                (X (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)) := by
  let b := hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl
  calc
    Tr (X ∘ₗ Y) = ∑ i : Fin (Module.finrank ℂ ℋ), inner ℂ (b i) ((X ∘ₗ Y) (b i)) := by
      simpa [QuantumState.Tr] using LinearMap.trace_eq_sum_inner (T := X ∘ₗ Y) b
    _ = ∑ i : Fin (Module.finrank ℂ ℋ), inner ℂ (b i) (X (Y (b i))) := by
      simp
    _ = ∑ i : Fin (Module.finrank ℂ ℋ),
          inner ℂ (b i)
            (X (((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ) • b i)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [b] at *
    _ = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * inner ℂ (b i) (X (b i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, inner_smul_right]
