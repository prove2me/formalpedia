-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.measurableSet_region
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:19.788397+00:00
-- url     : https://prove2.me/submissions/e24e5a44-188b-4008-b499-12f903b0c589

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Theorems.hex_75.hex_82.Thm_LinearEquiv_continuous


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) :
    MeasurableSet (region e t) := by
  apply measurableSet_le
  · exact (e.symm.continuous.comp (continuous_id.add continuous_const)).norm.measurable
  · exact measurable_const
end SoberonConvexBody.Ellipsoid
