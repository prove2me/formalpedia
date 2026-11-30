-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.continuous_coeffA
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:27.969826+00:00
-- url     : https://prove2.me/submissions/d3033e7c-ed1a-4b3a-bc74-f5270ab5bbea

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) : Continuous (coeffA e)  := by
  unfold SoberonConvexBody.Ellipsoid.coeffA
  have h : Continuous e.symm.toLinearMap := LinearMap.continuous_of_finiteDimensional _
  exact (continuous_norm.comp (h.comp continuous_subtype_val)).pow 2

