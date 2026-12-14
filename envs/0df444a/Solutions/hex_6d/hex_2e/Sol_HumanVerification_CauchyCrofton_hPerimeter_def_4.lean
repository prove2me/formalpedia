-- Prove2me | solution 4 for HumanVerification.CauchyCrofton.hPerimeter_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:10.081914+00:00
-- url     : https://prove2.me/submissions/4223f0df-9690-4b4e-a749-86dba2ebf54a

import Mathlib
import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
theorem solution (K : Body) :
    hPerimeter K = (μH[1] : Measure Point2) (frontier (K : Set Point2)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Point2; first | rfl | simp_all | ring | omega | grind | aesop)
