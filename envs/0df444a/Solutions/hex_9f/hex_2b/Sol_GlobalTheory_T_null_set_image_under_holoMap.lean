-- Prove2me | solution 1 for GlobalTheory.T.null_set_image_under_holoMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:27:02.383699+00:00
-- url     : https://prove2.me/submissions/32dc4b80-705d-4212-b57f-83794e13aad9

import Mathlib
import Definitions.hex_bc.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMap
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_6d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMapStatement
import Theorems.hex_1c.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_NullImage_isNull_image_of_holoMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X) (B : FinHolAtlas e Y) (h : Y → X) (Z : Set Y), HoloMap B A h → IsNull B Z → IsNull A (h '' Z) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.NullImage.isNull_image_of_holoMap | exact GlobalTheory.CompanionTheory.Ar.PB.NullImage.isNull_image_of_holoMap | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.NullImage.isNull_image_of_holoMap <;> assumption)
end _root_.GlobalTheory.T
