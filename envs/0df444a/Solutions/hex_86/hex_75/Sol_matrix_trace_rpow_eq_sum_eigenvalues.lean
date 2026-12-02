-- Prove2me | solution 1 for matrix_trace_rpow_eq_sum_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:24.971517+00:00
-- url     : https://prove2.me/submissions/f0d273f8-3b65-4a4f-9dc0-b8e19b4674a8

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
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hA0 : 0 ≤ A) (p : ℝ) :
    Matrix.trace (CFC.rpow A p)
      = ∑ i, (((hA.eigenvalues i) ^ p : ℝ) : ℂ) := by
  rw [CFC.rpow_eq_pow]
  rw [CFC.rpow_eq_cfc_real (a := A) (y := p) (ha := hA0)]
  have htrace :
      Matrix.trace (cfc (fun x : ℝ => x ^ p) A)
        = ((Matrix.charpoly (cfc (fun x : ℝ => x ^ p) A)).roots.sum) := by
    simpa using (Matrix.trace_eq_sum_roots_charpoly (A := cfc (fun x : ℝ => x ^ p) A))
  rw [htrace]
  rw [hA.charpoly_cfc_eq (f := fun x : ℝ => x ^ p)]
  have hroots :
      (Polynomial.roots
        (∏ i, (Polynomial.X - Polynomial.C ((((hA.eigenvalues i) ^ p : ℝ)) : ℂ))))
        = (Finset.univ.val.bind fun i =>
            Polynomial.roots
              (Polynomial.X - Polynomial.C ((((hA.eigenvalues i) ^ p : ℝ)) : ℂ))) := by
    exact Polynomial.roots_prod
      (f := fun i => (Polynomial.X - Polynomial.C ((((hA.eigenvalues i) ^ p : ℝ)) : ℂ)))
      (s := Finset.univ)
      (Finset.prod_ne_zero_iff.mpr (by
        intro i hi
        exact Polynomial.X_sub_C_ne_zero _))
  have hsum := congrArg Multiset.sum hroots
  simpa using hsum
