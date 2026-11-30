-- Prove2me | solution 1 for BN.dotProduct_mulVec_le_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:38.16591+00:00
-- url     : https://prove2.me/submissions/575bc47a-6c01-4cda-bac3-d1a144948f1a

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hnn : ∀ i j, 0 ≤ B i j) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x ≤ |x| ⬝ᵥ B *ᵥ |x| := by
  simp_rw [dot_mulVec_eq_sum_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have hx : x i * x j ≤ |x i| * |x j| :=
    (le_abs_self (x i * x j)).trans_eq (abs_mul (x i) (x j))
  calc
    x i * B i j * x j = B i j * (x i * x j) := by ring
    _ ≤ B i j * (|x i| * |x j|) := mul_le_mul_of_nonneg_left hx (hnn i j)
    _ = |x| i * B i j * |x| j := by simp [Pi.abs_apply]; ring
end BN
