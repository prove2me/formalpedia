-- Prove2me | solution 1 for weighted_reverse_young_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:45.692166+00:00
-- url     : https://prove2.me/submissions/8393ad74-41b2-4e5a-989f-52c2ff81366f

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_9b.hex_38.Thm_overlap_coeff_nonneg
import Theorems.hex_0b.hex_b5.Thm_overlap_coeff_row_sum
import Theorems.hex_07.hex_b2.Thm_overlap_coeff_col_sum
import Theorems.hex_f2.hex_0d.Thm_weighted_reverse_young_finset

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
    (bx bY : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ)
    (x y : Fin (Module.finrank ℂ ℋ) → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 ≤ y j) :
    (∑ i, x i ^ r) / r + (∑ j, y j ^ s) / s
      ≤ ∑ i, ∑ j, x i * y j * ‖inner ℂ (bx i) (bY j)‖ ^ 2 := by
  simpa using
    weighted_reverse_young_finset r s hr hs0 hs1 hrs x y
      (fun i j => ‖inner ℂ (bx i) (bY j)‖ ^ 2)
      hx hy (overlap_coeff_nonneg bx bY)
      (overlap_coeff_row_sum bx bY) (overlap_coeff_col_sum bx bY)
