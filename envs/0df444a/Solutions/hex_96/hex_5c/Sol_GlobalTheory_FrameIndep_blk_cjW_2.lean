-- Prove2me | solution 2 for GlobalTheory.FrameIndep.blk_cjW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:20.844005+00:00
-- url     : https://prove2.me/submissions/ece9a221-3d6d-4653-a3ad-6882a95aa717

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
theorem solution {ι : Type} [Fintype ι] {r : ℕ} (k l : ι → Matrix (Fin r) (Fin r) ℂ) (Y : WW ι r) (t : ι) :
    blk (cjW k l Y) t = k t * blk Y t * l t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
