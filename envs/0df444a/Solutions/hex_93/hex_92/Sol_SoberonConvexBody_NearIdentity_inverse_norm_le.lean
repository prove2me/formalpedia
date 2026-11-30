-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.inverse_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:47.78713+00:00
-- url     : https://prove2.me/submissions/02ae0a21-c010-47d2-ae9c-e19b9d64b525

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (k : Real) (hk : k ≤ 1/2)
    (he : forall x, norm (e x-x) ≤ k*norm x) (x : E4) :
    norm (e.symm x) ≤ 2*norm x := by
  have h := he (e.symm x)
  rw [e.apply_symm_apply, norm_sub_rev] at h
  have ht : norm (e.symm x) ≤ norm (e.symm x - x) + norm x := by
    have : e.symm x = (e.symm x - x) + x := by abel
    nth_rw 1 [this]
    exact norm_add_le _ _
  nlinarith [norm_nonneg (e.symm x)]
end SoberonConvexBody.NearIdentity
