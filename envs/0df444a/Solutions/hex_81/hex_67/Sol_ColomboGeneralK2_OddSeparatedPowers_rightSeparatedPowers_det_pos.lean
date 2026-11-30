-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.rightSeparatedPowers_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:01.379775+00:00
-- url     : https://prove2.me/submissions/f0f74879-e65c-4997-86fb-6b391f474b22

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
import Theorems.hex_9b.hex_22.Thm_ColomboGeneralK2_OddSeparatedPowers_transposedSeparatedPowerMatrix_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {z w : Fin m → ℝ}
    (hz : StrictMono z) (hw : StrictMono w) (hzw : ∀ i j, z i < w j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (w i - z j) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by
  exact transposedSeparatedPowerMatrix_det_pos hz hw hzw hmr
end ColomboGeneralK2.OddSeparatedPowers
