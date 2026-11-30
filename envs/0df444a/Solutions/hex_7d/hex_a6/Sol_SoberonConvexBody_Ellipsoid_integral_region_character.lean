-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.integral_region_character
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:30.075443+00:00
-- url     : https://prove2.me/submissions/9094d6b3-e073-45ec-9d1b-f44d9844c04b

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Theorems.hex_ad.hex_59.Thm_SoberonConvexBody_Ellipsoid_measurable_ambientCharacter
import Theorems.hex_13.hex_95.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_angular
import Theorems.hex_bc.hex_3c.Thm_SoberonConvexBody_Ellipsoid_measurableSet_region
import Theorems.hex_f6.hex_d2.Thm_SoberonConvexBody_Ellipsoid_continuous_radius
import Theorems.hex_6c.hex_21.Thm_SoberonConvexBody_Ellipsoid_radial_mem_iff
import Theorems.hex_c7.hex_11.Thm_SoberonConvexBody_Ellipsoid_radius_pos
import Theorems.hex_a8.hex_50.Thm_SoberonConvexBody_angular_setIntegral


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (I : Walsh4.Index) :
    (∫ x in region e t, ambientCharacter I x) =
      (1/4 : Real) * ∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4
        ∂sphereVolume := by
  exact angular_setIntegral (region e t) (measurableSet_region e t)
    (fun u => radius e t u ^ 4) ((continuous_radius e t).pow 4).measurable
    (fun _ => pow_nonneg (radius_pos e t ht _).le _)
    (radial_mem_iff e t ht) (ambientCharacter I) (measurable_ambientCharacter I)
    (fun r hr x _ => ambientCharacter_angular I r hr x)
end SoberonConvexBody.Ellipsoid
