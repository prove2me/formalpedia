-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.nearestPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:05:09.363069+00:00
-- url     : https://prove2.me/submissions/7c50bb28-d78f-47da-a2c9-878596bf9b4b

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Theorems.hex_39.hex_a9.Thm_HumanVerification_CauchyCrofton_nearestPoint_spec

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (x : Point2) :
    nearestPoint K x ∈ (K : Set Point2) :=
  (nearestPoint_spec K x).1
end HumanVerification.CauchyCrofton
