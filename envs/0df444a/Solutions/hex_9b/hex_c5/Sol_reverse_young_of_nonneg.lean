-- Prove2me | solution 1 for reverse_young_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:50:00.471596+00:00
-- url     : https://prove2.me/submissions/5f4d97be-34ff-4831-a169-1b5e714d959c

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Theorems.hex_61.hex_ca.Thm_reverse_young_of_pos

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {r s : ℝ} (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1)
    (hrs : 1 / r + 1 / s = 1) :
    a ^ r / r + b ^ s / s ≤ a * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [Real.zero_rpow (ne_of_gt hs0), zero_div, add_zero, mul_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ha _).le hr.le
  · exact reverse_young_of_pos ha hb_pos hr hs0 hs1 hrs
