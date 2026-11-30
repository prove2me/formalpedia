-- Prove2me | solution 1 for SumsDifferences.one_le_of_pair_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:26:45.946491+00:00
-- url     : https://prove2.me/submissions/5b5e07b1-0c34-47e1-b5a4-12e4777d329f

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam) : 1 ≤ lam := by
  have h := hpair {0} {0, 1}
  have e1 : ({0} : Finset ℤ) - {0, 1} = {0, -1} := by decide
  have e2 : ({0} : Finset ℤ) + {0, 1} = {0, 1} := by decide
  rw [e1, e2] at h
  norm_num at h
  by_contra hlt
  push_neg at hlt
  have : (2 : ℝ) ^ lam < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_one] at this
  linarith
end SumsDifferences
