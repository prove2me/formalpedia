-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.inverse_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:56.941042+00:00
-- url     : https://prove2.me/submissions/be0d1b0c-903b-4459-996c-fabe3458bfe4

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Theorems.hex_93.hex_92.Thm_SoberonConvexBody_NearIdentity_inverse_norm_le

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (k : Real) (hk0 : 0 ≤ k)
    (hk : k ≤ 1/2) (he : forall x, norm (e x-x) ≤ k*norm x) (x : E4) :
    norm (e.symm x-x) ≤ 2*k*norm x := by
  have h := he (e.symm x)
  rw [e.apply_symm_apply, norm_sub_rev] at h
  have hn := inverse_norm_le e k hk he x
  have hm := mul_le_mul_of_nonneg_left hn hk0
  nlinarith
end SoberonConvexBody.NearIdentity
