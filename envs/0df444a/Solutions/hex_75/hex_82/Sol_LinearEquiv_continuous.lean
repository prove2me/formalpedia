-- Prove2me | solution 1 for LinearEquiv.continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:42.480375+00:00
-- url     : https://prove2.me/submissions/09e733de-d32e-4969-a14a-395056339ac6

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
namespace _root_.LinearEquiv
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) : Continuous e :=
  e.toLinearMap.continuous_of_finiteDimensional
end _root_.LinearEquiv
end SoberonConvexBody.Ellipsoid
