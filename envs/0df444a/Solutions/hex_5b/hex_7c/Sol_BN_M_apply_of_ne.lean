-- Prove2me | solution 1 for BN.M_apply_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:43:35.557652+00:00
-- url     : https://prove2.me/submissions/83e4b530-7acd-4d85-88ae-8f7a55ad64d7

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_aa.hex_1e.Thm_BN_M_apply
import Theorems.hex_69.hex_2e.Thm_BN_laplacianCoeff_correction_offDiag
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) (hX : X.IsSymm) {i j : n} (hij : i ≠ j) :
    M X i j = posPart X i j ^ 2 := by
  rw [M_apply, laplacianCoeff_correction_offDiag X hij]
  rcases lt_or_gt_of_ne hij with hij | hji
  · have : ¬ j < i := not_lt.mpr hij.le
    simp [laplacianCoeff, posPart_apply, hij, this]
    split_ifs with hneg
    · rw [max_eq_right hneg.le]; ring
    · rw [max_eq_left (not_lt.mp hneg)]; ring
  · have : ¬ i < j := not_lt.mpr hji.le
    have hsym : X j i = X i j := hX.apply i j
    simp [laplacianCoeff, posPart_apply, this, hji]
    rw [hsym]
    split_ifs with hneg
    · rw [max_eq_right hneg.le]; ring
    · rw [max_eq_left (not_lt.mp hneg)]; ring
end BN
