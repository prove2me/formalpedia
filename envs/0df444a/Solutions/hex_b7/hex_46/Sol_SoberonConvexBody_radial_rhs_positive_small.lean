-- Prove2me | solution 1 for SoberonConvexBody.radial_rhs_positive_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:01:17.113867+00:00
-- url     : https://prove2.me/submissions/1f055cee-152d-448d-a99f-19dbbd224156

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution (tau : ℝ) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      ∀ eps, |eps| < eps0 →
        ∀ u : E4, ‖u‖ = 1 → 0 < 1 + eps * angularPerturbation tau u := by
  rcases angularPerturbation_bounded_on_sphere tau with ⟨M, hM, hbound⟩
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  intro eps heps u hu
  have hf := hbound u hu
  have hprod : |eps * angularPerturbation tau u| < 1 := by
    calc
      |eps * angularPerturbation tau u|
          = |eps| * |angularPerturbation tau u| := abs_mul _ _
      _ ≤ |eps| * M := mul_le_mul_of_nonneg_left hf (abs_nonneg eps)
      _ < M⁻¹ * M := mul_lt_mul_of_pos_right heps hM
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hM)
  have hlower : -1 < eps * angularPerturbation tau u := (abs_lt.mp hprod).1
  linarith
end SoberonConvexBody
