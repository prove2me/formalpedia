-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.transposedSeparatedPowerMatrix_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:35.292702+00:00
-- url     : https://prove2.me/submissions/426cc59a-128a-42f9-ac1b-b2a27195da41

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Theorems.hex_1c.hex_ff.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowerMatrix_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (z i - y j) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by
  have h := separatedPowerMatrix_det_pos hy hz hyz hmr
  have hmatrix : (Matrix.of fun i j ↦ (z i - y j) ^ r :
      Matrix (Fin m) (Fin m) ℝ) = (separatedPowerMatrix m r y z)ᵀ := by
    rfl
  rw [hmatrix, Matrix.det_transpose]
  exact h
end ColomboGeneralK2.OddSeparatedPowers
