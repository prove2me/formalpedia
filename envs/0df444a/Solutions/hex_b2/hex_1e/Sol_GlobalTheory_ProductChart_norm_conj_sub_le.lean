-- Prove2me | solution 1 for GlobalTheory.ProductChart.norm_conj_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:28:38.825388+00:00
-- url     : https://prove2.me/submissions/54e12d8b-b74b-4ad2-8fbd-1ae575662b05

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ProductChart
theorem _root_.solution {x y e : A} {a : ℝ} (hx : ‖x - 1‖ ≤ a - 1) (hy : ‖y - 1‖ ≤ a - 1)
    (he : ‖e‖ ≤ 1) : ‖x * e * y - e‖ ≤ a * a - 1 := by
  have h : x * e * y - e = (x - 1) * e * (y - 1) + (x - 1) * e + e * (y - 1) := by noncomm_ring
  have ha : 0 ≤ a - 1 := (norm_nonneg _).trans hx
  have h1 : ‖(x - 1) * e‖ ≤ a - 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul hx he (norm_nonneg _) ha; linarith)
  have h2 : ‖e * (y - 1)‖ ≤ a - 1 := (norm_mul_le _ _).trans (by
    have := mul_le_mul he hy (norm_nonneg _) zero_le_one; linarith)
  have h4 : ‖(x - 1) * e * (y - 1)‖ ≤ (a - 1) * (a - 1) := (norm_mul_le _ _).trans
    (mul_le_mul h1 hy (norm_nonneg _) ha)
  have h3 := norm_add₃_le (a := (x - 1) * e * (y - 1)) (b := (x - 1) * e) (c := e * (y - 1))
  rw [h]; nlinarith
end GlobalTheory.ProductChart
