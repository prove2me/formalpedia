-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.norm_four_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:54.14948+00:00
-- url     : https://prove2.me/submissions/52a0fc72-70db-42cf-b769-e6abaefe3a74

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (x : E4) (a : Real) (ha : 0 ≤ a)
    (h : forall i : Fin 4, |x i| ≤ a) : norm x ≤ 4*a := by
  have hs : forall i : Fin 4, (x i)^2 ≤ a^2 := by
    intro i
    have hi := abs_le.mp (h i)
    nlinarith [sq_abs (x i)]
  have hsum : (∑ i : Fin 4, (x i)^2) ≤ 4*a^2 := by
    calc
      (∑ i : Fin 4, (x i)^2) ≤ ∑ _i : Fin 4, a^2 :=
        Finset.sum_le_sum (fun i _ => hs i)
      _ = 4*a^2 := by simp
  have hn : (norm x)^2 ≤ (4*a)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    nlinarith [sq_nonneg a]
  nlinarith [norm_nonneg x]
end SoberonConvexBody.NearIdentity
