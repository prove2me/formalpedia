-- Prove2me | solution 1 for WernerTwoCopy.corollary_6_7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:08:12.912042+00:00
-- url     : https://prove2.me/submissions/bb344d76-2b9c-4471-8ac1-a5d9b4428c2f

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_aa.hex_4b.Def_WernerTwoCopy_Phi

open Matrix
open scoped ComplexOrder

open WernerTwoCopy in
theorem solution (d1 d2 : ℕ) (u v s t : Fin d1 × Fin d2 → ℂ) :
    phiInner (outer u v) (outer s t) = phiInner (outer t v) (outer s u) := by
  simp only [phiInner, frobInner, tr1, tr2, outer, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p]; rw [Finset.sum_comm]
    conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
