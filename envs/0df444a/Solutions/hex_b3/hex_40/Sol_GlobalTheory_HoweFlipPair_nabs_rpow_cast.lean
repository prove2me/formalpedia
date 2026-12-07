-- Prove2me | solution 1 for GlobalTheory.HoweFlipPair.nabs_rpow_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:01.909868+00:00
-- url     : https://prove2.me/submissions/56286591-45ff-4318-970f-a0dd6152d49b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_39.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairContragredientQuotientStatement
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_4e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRank
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_be.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.SplitFlip Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweFlipPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.HoweFlipPair
theorem _root_.solution (x : kˣ) (r : ℝ) : ((nabs k x ^ r : ℝ) : ℂ) = apow x (r : ℂ) := by
  rw [apow, Complex.ofReal_cpow (show (0 : ℝ) ≤ nabs k x from NNReal.coe_nonneg _)]
end GlobalTheory.HoweFlipPair
