-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.WyKR.stepEmb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:18:11.87915+00:00
-- url     : https://prove2.me/submissions/e2c8f0b6-db6a-4001-8750-15848e6dc861

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
import Theorems.hex_08.hex_55.Thm_CompanionTheory_RgExh_Dec_L_WyKR_sv_inj
import Theorems.hex_b5.hex_c0.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepEmb_apply
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}
namespace CompanionTheory.RgExh.Dec.L.WyKR
theorem _root_.solution (A : KAct ε X) (z : ℂ) : Function.Injective (stepEmb A z) := by
  intro u v h
  apply sv_inj
  funext i
  apply A.inj
  have h' := congrFun h i
  rwa [stepEmb_apply, stepEmb_apply] at h'
end CompanionTheory.RgExh.Dec.L.WyKR
