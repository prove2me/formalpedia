-- Prove2me | solution 1 for Formalism.L2.Th1.G.TwoKernelNormBounds.norm_mul_le_one_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:38:47.006309+00:00
-- url     : https://prove2.me/submissions/2203d6e3-08c6-4ff1-a86f-9636e1bf1720

import Definitions.hex_b0.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementK
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel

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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.G.TwoKernelNormBounds
namespace Formalism.L2.Th1.G.TwoKernelNormBounds
theorem _root_.solution {K : Type} [NormedField K] (S th : K) (r : ℝ) (hr : 0 < r)
    (hS : ‖S‖ ≤ r ^ (-(1 / 2 : ℝ))) (hth : ‖th‖ ≤ r ^ (1 / 2 : ℝ)) : ‖S * th‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖S‖ * ‖th‖ ≤ r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) :=
        mul_le_mul hS hth (norm_nonneg _) (Real.rpow_nonneg hr.le _)
    _ = 1 := by rw [← Real.rpow_add hr]; norm_num
end Formalism.L2.Th1.G.TwoKernelNormBounds
