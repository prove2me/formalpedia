-- Prove2me | solution 1 for BN.laplacianCoeff_correction_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:37:37.972058+00:00
-- url     : https://prove2.me/submissions/56f7eddc-19e6-4ce5-b7da-ba697739b5b0

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_60.hex_25.Thm_BN_vecMulVec_sub_single_offDiag
import Theorems.hex_ea.hex_a7.Thm_BN_sum_sum_ite_eq_pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    ∑ p, ∑ q, laplacianCoeff X p q * vecMulVec (e p - e q) (e p - e q) i j =
      - laplacianCoeff X i j - laplacianCoeff X j i := by
  simp_rw [vecMulVec_sub_single_offDiag hij]
  have hdecomp (p q : n) :
      laplacianCoeff X p q *
          (if p = i ∧ q = j then (-1 : ℝ) else if p = j ∧ q = i then -1 else 0) =
        (if p = i ∧ q = j then -laplacianCoeff X i j else 0) +
          (if p = j ∧ q = i then -laplacianCoeff X j i else 0) := by
    by_cases h1 : p = i ∧ q = j
    · simp [h1]
      exact fun h_eq _ ↦ (hij h_eq).elim
    · by_cases h2 : p = j ∧ q = i
      · simp [h2]
        exact fun h_eq _ ↦ (hij h_eq.symm).elim
      · simp [h1, h2]
  simp_rw [hdecomp, sum_add_distrib]
  rw [sum_sum_ite_eq_pair, sum_sum_ite_eq_pair]
  ring
end BN
