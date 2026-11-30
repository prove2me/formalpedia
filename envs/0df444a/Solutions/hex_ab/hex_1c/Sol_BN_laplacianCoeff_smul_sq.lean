-- Prove2me | solution 1 for BN.laplacianCoeff_smul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:53.779393+00:00
-- url     : https://prove2.me/submissions/c6db69da-9d81-47f7-813f-44a2ec18b667

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution (c : ℝ) (hc : 0 ≤ c) (X : Matrix n n ℝ) (i j : n) :
    laplacianCoeff ((c ^ 2) • X) i j = c ^ 4 * laplacianCoeff X i j := by
  unfold laplacianCoeff
  by_cases hij : i < j
  · simp only [hij, true_and]
    have hxij : ((c ^ 2) • X) i j = c * c * X i j := by
      rw [Matrix.smul_apply, smul_eq_mul, pow_two]
    rw [hxij]
    rcases eq_or_lt_of_le hc with rfl | hpos
    · simp
    · have hc2 : 0 < c * c := mul_pos hpos hpos
      by_cases hneg : X i j < 0
      · have : c * c * X i j < 0 := mul_neg_of_pos_of_neg hc2 hneg
        simp [hneg, this]
        ring
      · have : ¬ c * c * X i j < 0 := by
          rw [not_lt] at hneg ⊢
          exact mul_nonneg (mul_nonneg hpos.le hpos.le) hneg
        simp [hneg, this]
  · simp [hij]
end BN
