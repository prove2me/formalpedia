-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_eq_shifted_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:36.395558+00:00
-- url     : https://prove2.me/submissions/771ba68c-161d-4fe1-8c13-a0a510f074a9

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

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution (m r : Nat) (c : ℝ)
    (y z : Fin m → ℝ) :
    separatedPowerMatrix m r y z = shiftedLeft m r c y * shiftedRight m r c z := by
  ext i j
  change (z j - y i) ^ r = ∑ k : Fin (r + 1),
    ((r.choose (k : Nat) : ℝ) * (c - y i) ^ (k : Nat)) *
      (z j - c) ^ (r - (k : Nat))
  rw [Finset.sum_fin_eq_sum_range]
  rw [show z j - y i = (c - y i) + (z j - c) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [dif_pos (Finset.mem_range.mp hk)]
  ring
end ColomboGeneralK2.OddSeparatedPowers
