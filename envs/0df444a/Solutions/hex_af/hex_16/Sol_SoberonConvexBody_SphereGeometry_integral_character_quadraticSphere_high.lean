-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere_high
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:53.938546+00:00
-- url     : https://prove2.me/submissions/0608f465-8689-483c-b969-0b0286c5c5cc

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Theorems.hex_d9.hex_e6.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (I : Finset (Fin 4)) (hI : 3 ≤ I.card)
    (a : Real) (b : Fin 4 -> Real) (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter I u * quadraticSphere a b m u
      ∂sphereVolume) = 0 := by
  have hn : I.Nonempty := Finset.card_pos.mp (by omega)
  rw [integral_character_quadraticSphere I hn]
  have hsingle (i : Fin 4) : I ≠ {i} := by intro he; subst I; simp at hI
  have hpair (i j : Fin 4) : I ≠ {i,j} := by
    intro he
    subst I
    have hc : ({i,j} : Finset (Fin 4)).card ≤ 2 := by
      calc
        _ ≤ ({j} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega
  simp [hsingle, hpair]
end SoberonConvexBody.SphereGeometry
