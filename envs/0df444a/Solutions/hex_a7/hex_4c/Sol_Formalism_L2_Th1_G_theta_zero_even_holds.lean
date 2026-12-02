-- Prove2me | solution 1 for Formalism.L2.Th1.G.theta_zero_even_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:02.996514+00:00
-- url     : https://prove2.me/submissions/3c4bf168-f0f9-41bb-a9a4-08d2e797f42b

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_63.hex_e7.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_odd_coeff_of_rescale
import Theorems.hex_b4.hex_74.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_rescale_of_odd_coeff
import Theorems.hex_9b.hex_43.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_odd_coeff_lam
import Theorems.hex_be.hex_6a.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_rescale_wTr
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_05.hex_73.Thm_Formalism_L2_Th1_C_Gram_constantCoeff_lam
import Theorems.hex_fc.hex_bb.Thm_Formalism_L2_Th1_C_constantCoeff_lam
import Theorems.hex_0e.hex_13.Thm_Formalism_L2_Th1_C_constantCoeff_pExp
import Theorems.hex_f0.hex_84.Thm_Formalism_L2_Th1_C_mvExpLaws
import Theorems.hex_5f.hex_ff.Thm_Formalism_L2_Th1_C_rescale_pExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open GramFrameCompositionTwoFacts
namespace Formalism.L2.Th1.G
theorem _root_.solution : ThetaZeroEven := by
  intro K _ _ W x0 y0 s2 hE h2
  have c2 : PowerSeries.constantCoeff (-(lam (wTr W x0 y0) s2)) = 0 := by
    rw [map_neg, constantCoeff_lam, neg_zero]
  refine ⟨constantCoeff_pExp mvExpLaws _ c2, ?_⟩
  have hw := odd_coeff_of_rescale (rescale_wTr W x0 y0 hE h2)
  have hl : PowerSeries.rescale (-1 : K) (lam (wTr W x0 y0) s2) = lam (wTr W x0 y0) s2 :=
    rescale_of_odd_coeff (odd_coeff_lam hw s2)
  refine odd_coeff_of_rescale ?_
  change PowerSeries.rescale (-1 : K) (pExp (-(lam (wTr W x0 y0) s2))) = pExp _
  rw [rescale_pExp _ _ c2, map_neg, hl]
end Formalism.L2.Th1.G
