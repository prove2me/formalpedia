-- Prove2me | solution 1 for GlobalTheory.FrameIndep.blk_cjW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:32.825762+00:00
-- url     : https://prove2.me/submissions/e9b9e04d-6f5c-4982-9188-0c11487ddf5b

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
namespace GlobalTheory.FrameIndep
theorem _root_.solution {ι : Type} [Fintype ι] {r : ℕ} (k l : ι → Matrix (Fin r) (Fin r) ℂ) (Y : WW ι r) (t : ι) :
    blk (cjW k l Y) t = k t * blk Y t * l t := by
  ext a b; simp [cjW, blk]
end GlobalTheory.FrameIndep
