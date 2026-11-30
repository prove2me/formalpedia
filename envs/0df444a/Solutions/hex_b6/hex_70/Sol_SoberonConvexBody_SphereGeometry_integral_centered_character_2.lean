-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_centered_character
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:35.468619+00:00
-- url     : https://prove2.me/submissions/4c5e608f-c054-461b-885b-ac51b2137865

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Theorems.hex_22.hex_cf.Thm_SoberonConvexBody_Cells_signCharacter_on_frame
import Theorems.hex_af.hex_e8.Thm_SoberonConvexBody_SphereGeometry_integral_comp_sphereMap
import Theorems.hex_4e.hex_47.Thm_SoberonConvexBody_SphereGeometry_integral_coordinateCharacter_eq_zero


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (I : Walsh4.Index) (hI : I.Nonempty) :
    (∫ u : UnitSphere, Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V)
      ∂ sphereVolume) = 0 := by
  rw [← integral_comp_sphereMap hq.toIsometry]
  simp_rw [sphereMap_coe, Cells.signCharacter_on_frame]
  exact integral_coordinateCharacter_eq_zero I hI
end SoberonConvexBody.SphereGeometry
