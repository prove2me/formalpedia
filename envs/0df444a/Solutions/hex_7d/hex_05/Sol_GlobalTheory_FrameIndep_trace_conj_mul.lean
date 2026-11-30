-- Prove2me | solution 1 for GlobalTheory.FrameIndep.trace_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:01.676734+00:00
-- url     : https://prove2.me/submissions/fc859ad9-fc62-4177-93f3-39f1220b8ab4

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj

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
theorem _root_.solution {r : ℕ} {k l Y Z : Matrix (Fin r) (Fin r) ℂ} (hlk : l * k = 1) :
    ((k * Y * l) * (k * Z * l)).trace = (Y * Z).trace := by
  have : (k * Y * l) * (k * Z * l) = k * (Y * Z) * l := by
    calc (k * Y * l) * (k * Z * l) = k * Y * (l * k) * Z * l := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hlk]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [this, trace_conj hlk]
end GlobalTheory.FrameIndep
