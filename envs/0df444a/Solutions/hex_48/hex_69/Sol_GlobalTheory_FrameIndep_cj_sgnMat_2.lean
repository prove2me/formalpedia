-- Prove2me | solution 2 for GlobalTheory.FrameIndep.cj_sgnMat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:31.08115+00:00
-- url     : https://prove2.me/submissions/8cbd17ff-e49f-4cb4-943e-f7e145c7b322

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
theorem solution (r p : ℕ) : cj (sgnMat r p) = sgnMat r p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
