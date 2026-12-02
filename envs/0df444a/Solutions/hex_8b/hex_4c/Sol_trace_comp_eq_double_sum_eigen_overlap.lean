-- Prove2me | solution 1 for trace_comp_eq_double_sum_eigen_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:56.087868+00:00
-- url     : https://prove2.me/submissions/bb360d91-1164-4091-b68c-53ebfdadb5ea

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_70.hex_06.Thm_trace_comp_eq_sum_eigen_right
import Theorems.hex_46.hex_da.Thm_inner_apply_eq_sum_eigen_overlap

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ℋ : Type u} [Qudit ℋ]
    (X Y : L ℋ) (hX : X.IsPositive) (hY : Y.IsPositive) :
    Tr (X ∘ₗ Y)
      = ∑ j : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j : ℝ) : ℂ)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
                  * Complex.normSq (inner ℂ
                      (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)
                      (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl j))) := by
  calc
    Tr (X ∘ₗ Y)
        = ∑ j : Fin (Module.finrank ℂ ℋ),
            ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j : ℝ) : ℂ)
              * inner ℂ
                  (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl j)
                  (X (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl j)) := by
      simpa [Finset.sum_mul] using trace_comp_eq_sum_eigen_right X Y hY
    _ = ∑ j : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j : ℝ) : ℂ)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
                  * Complex.normSq (inner ℂ
                      (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)
                      (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl j))) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [inner_apply_eq_sum_eigen_overlap X hX
        (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl) j]
