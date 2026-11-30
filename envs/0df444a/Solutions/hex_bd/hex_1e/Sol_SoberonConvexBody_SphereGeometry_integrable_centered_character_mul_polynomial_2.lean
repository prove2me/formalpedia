-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integrable_centered_character_mul_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:54.187436+00:00
-- url     : https://prove2.me/submissions/20cfdb75-321c-482e-a414-d449513a0b5c

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Theorems.hex_05.hex_e7.Thm_SoberonConvexBody_Cells_measurable_signCharacter
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
attribute [local simp] SoberonConvexBody.Walsh4.abs_char



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> V) (I : Walsh4.Index) :
    Integrable (fun u : UnitSphere =>
      Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V) *
        Tensors.tensorPolynomial tau (u : V)) sphereVolume := by
  apply integrable_sign_mul_continuous
  · exact (Cells.measurable_signCharacter _ I).comp measurable_subtype_coe
  · intro u
    exact Walsh4.abs_char I (Cells.pattern ⟨ q, fun _ => 0 ⟩ (u : V))
  · unfold Tensors.tensorPolynomial Tensors.A Tensors.A0 Tensors.C
      Tensors.B Tensors.nForm Tensors.mForm
    fun_prop
end SoberonConvexBody.SphereGeometry
