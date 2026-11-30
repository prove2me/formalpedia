-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.radial_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:39.191703+00:00
-- url     : https://prove2.me/submissions/9dedbe48-e8d7-4d92-8da8-7b2ae0e5d793

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_34.hex_6f.Thm_SoberonConvexBody_Ellipsoid_coeffA_pos
import Theorems.hex_c7.hex_11.Thm_SoberonConvexBody_Ellipsoid_radius_pos
import Theorems.hex_09.hex_a4.Thm_SoberonConvexBody_Ellipsoid_radial_equation
import Theorems.hex_96.hex_22.Thm_SoberonConvexBody_EllipsoidScalar_quadratic_le_iff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (u : UnitSphere) (r : Set.Ioi (0 : Real)) :
    (r : Real) • (u : E4) ∈ region e t ↔ (r : Real)^4 ≤ radius e t u ^ 4 := by
  have hr : 0 ≤ (r : Real) := r.property.le
  have hp := (radius_pos e t ht u).le
  have hpow := pow_le_pow_iff_left₀ hr hp (by norm_num : (4 : Nat) ≠ 0)
  rw [hpow]
  change norm (e.symm ((r : Real) • (u : E4)+t)) ≤ 1 ↔ _
  have hsq : norm (e.symm ((r : Real) • (u : E4)+t)) ≤ 1 ↔
      norm (e.symm ((r : Real) • (u : E4)+t))^2 ≤ 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (e.symm ((r : Real) • (u : E4)+t))]
  rw [hsq,radial_equation]
  exact EllipsoidScalar.quadratic_le_iff _ _ _ _ (coeffA_pos e u) ht hr
end SoberonConvexBody.Ellipsoid
