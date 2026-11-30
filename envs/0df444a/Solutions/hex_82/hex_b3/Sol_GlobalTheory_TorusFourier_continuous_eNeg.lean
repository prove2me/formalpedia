-- Prove2me | solution 1 for GlobalTheory.TorusFourier.continuous_eNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:18.186049+00:00
-- url     : https://prove2.me/submissions/14371e00-7107-4450-8ade-b63737fc93e7

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (χ : W →ₗ[ℝ] ℝ) : Continuous (eNeg χ) := by
  have := χ.continuous_of_finiteDimensional
  unfold eNeg
  fun_prop
end GlobalTheory.TorusFourier
