-- Prove2me | solution 1 for Formalism.L2.Th1.G.GramFrameCompositionTwoFacts.rescale_wTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:34:53.868154+00:00
-- url     : https://prove2.me/submissions/d3688d1b-c787-4a9c-8c6f-5697e5fc70df

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_9d.hex_1c.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_negY_two
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_a0.hex_40.Thm_Formalism_L2_Th1_A_iSerSpec
import Theorems.hex_5c.hex_1d.Thm_Formalism_L2_Th1_A_logNeg
import Theorems.hex_54.hex_70.Thm_Formalism_L2_Th1_A_plusNeg
import Theorems.hex_1f.hex_cc.Thm_Formalism_L2_Th1_C_rescale_C_eq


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
open Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
theorem _root_.solution (W : WeierstrassCurve K) (x0 y0 : K) (hE : W.toAffine.Equation x0 y0)
    (h2 : 2 * y0 + W.a₁ * x0 + W.a₃ = 0) :
    PowerSeries.rescale (-1 : K) (wTr W x0 y0) = wTr W x0 y0 := by
  have he : PowerSeries.HasSubst (expSer W) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (Formalism.L2.Th1.A.expSpec K W).1
  have hi : PowerSeries.HasSubst (Formalism.L2.Th1.A.iSer W) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (Formalism.L2.Th1.A.iSerSpec K W).1
  have hX : ((-1 : K) • (PowerSeries.X : PowerSeries K)) = -PowerSeries.X := by
    rw [neg_smul, one_smul]
  unfold wTr
  rw [map_add, rescale_C_eq, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply he (PowerSeries.HasSubst.smul_X' (-1 : K)), hX,
    (Formalism.L2.Th1.A.logNeg K W).2, ← PowerSeries.subst_comp_subst_apply hi he,
    Formalism.L2.Th1.A.plusNeg K W x0 y0 hE, negY_two W x0 y0 h2]
end Formalism.L2.Th1.G.GramFrameCompositionTwoFacts
