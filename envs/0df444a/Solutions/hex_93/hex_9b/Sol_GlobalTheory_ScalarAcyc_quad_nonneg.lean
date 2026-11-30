-- Prove2me | solution 1 for GlobalTheory.ScalarAcyc.quad_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:39:34.790446+00:00
-- url     : https://prove2.me/submissions/866b2576-710a-48b6-9b67-a82b49345219

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
import Theorems.hex_93.hex_40.Thm_GlobalTheory_siegel_two_im_quad_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalarAcyc
namespace GlobalTheory.ScalarAcyc
theorem _root_.solution {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T) (x : Fin g → ℂ) :
    (∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c * (starRingEnd ℂ (x a) * x c)).im = 0 ∧
    0 ≤ (∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c * (starRingEnd ℂ (x a) * x c)).re :=
  GlobalTheory.siegel_two_im_quad_nonneg T hT x
end GlobalTheory.ScalarAcyc
