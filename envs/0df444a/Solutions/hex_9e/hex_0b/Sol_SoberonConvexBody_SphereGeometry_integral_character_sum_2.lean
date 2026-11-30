-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_character_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:27.42713+00:00
-- url     : https://prove2.me/submissions/40ea76e1-d4f5-4fa0-b328-56523ef9c0af

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution {J : Type*} (s : Finset J)
    (I : Finset (Fin 4)) (f : J -> UnitSphere -> Real)
    (hf : ∀ j ∈ s, Continuous (f j)) :
    (∫ u : UnitSphere, coordinateCharacter I u * (∑ j ∈ s, f j u)
      ∂sphereVolume) =
      ∑ j ∈ s, ∫ u : UnitSphere, coordinateCharacter I u * f j u
        ∂sphereVolume := by
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun j hj =>
    integrable_sign_mul_continuous (coordinateCharacter I) (f j)
      (measurable_coordinateCharacter I) (abs_coordinateCharacter I) (hf j hj))
end SoberonConvexBody.SphereGeometry
