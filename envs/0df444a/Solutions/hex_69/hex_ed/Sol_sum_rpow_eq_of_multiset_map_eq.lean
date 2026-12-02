-- Prove2me | solution 1 for sum_rpow_eq_of_multiset_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:29.757546+00:00
-- url     : https://prove2.me/submissions/6148284f-a090-4e9a-88cb-a4e2245db8b4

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
theorem _root_.solution {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (p : ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    (∑ i, (f i) ^ p) = ∑ i, (g i) ^ p := by
  have hpow := congrArg (Multiset.map (fun x : ℝ => x ^ p)) h
  have hsum := congrArg Multiset.sum hpow
  simpa using hsum
