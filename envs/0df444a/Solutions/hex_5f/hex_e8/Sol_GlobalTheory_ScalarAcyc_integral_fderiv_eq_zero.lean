-- Prove2me | solution 1 for GlobalTheory.ScalarAcyc.integral_fderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:47.530803+00:00
-- url     : https://prove2.me/submissions/7b8c1107-5a4c-4a91-a06b-4d8ff22ca58f

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_TorsionForm_FlatAcyc_setIntegral_fderiv_apply_eq_zero_of_periodic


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
theorem _root_.solution {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g))
    (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hD : IsAddFundamentalDomain M.toAddSubgroup D volume) (F : Fl g → ℂ) (hF : ContDiff ℝ 1 F)
    (hper : ∀ l ∈ M, ∀ x, F (x + l) = F x) (y : Fl g) : ∫ x in D, fderiv ℝ F x y = 0 :=
  GlobalTheory.TorsionForm.FlatAcyc.setIntegral_fderiv_apply_eq_zero_of_periodic M D hDm hDb hD F hF hper y
end GlobalTheory.ScalarAcyc
