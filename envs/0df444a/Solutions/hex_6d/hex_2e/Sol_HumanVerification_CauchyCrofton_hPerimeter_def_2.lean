-- Prove2me | solution 2 for HumanVerification.CauchyCrofton.hPerimeter_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T19:23:43.109762+00:00
-- url     : https://prove2.me/submissions/4fc0a40c-8b00-4e5f-a8bb-3a03195c2adb

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

set_option maxHeartbeats 400000 in
theorem solution (K : Body) :
    hPerimeter K = (μH[1] : Measure Point2) (frontier (K : Set Point2)) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [Body, Point2, hPerimeter]; done)
  | (simp [Body, Point2, hPerimeter] <;> ring)
  | (unfold Body Point2 hPerimeter <;> simp)
  | (simp only [Body, Point2, hPerimeter] <;> rfl)
