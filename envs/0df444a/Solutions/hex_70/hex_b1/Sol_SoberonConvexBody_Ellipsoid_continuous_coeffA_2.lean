-- Prove2me | solution 2 for SoberonConvexBody.Ellipsoid.continuous_coeffA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:40.508539+00:00
-- url     : https://prove2.me/submissions/13ed3d29-6e37-451d-8cea-e6d4b2a4feec

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_75.hex_82.Thm_LinearEquiv_continuous

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) : Continuous (coeffA e) :=
  (e.symm.continuous.comp continuous_subtype_val).norm.pow 2
end SoberonConvexBody.Ellipsoid
