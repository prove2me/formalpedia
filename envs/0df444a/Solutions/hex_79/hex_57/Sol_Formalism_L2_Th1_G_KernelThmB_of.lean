-- Prove2me | solution 1 for Formalism.L2.Th1.G.KernelThmB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:34:58.545253+00:00
-- url     : https://prove2.me/submissions/9c0f4bb8-94af-4577-bccc-293328f7f228

import Definitions.hex_b0.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementK
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Theorems.hex_d3.hex_d6.Thm_Formalism_DworkPowerSeriesWeights_thmB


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
open TwoKernelNormBounds
namespace Formalism.L2.Th1.G
theorem _root_.solution (hS : KernelShape) : KernelThmB := by
  intro K _ _ _ l linv ph d hlp hu hph hSh hd0 hd1 H _ _ N0 N1 n _ c A u th Q2 h2 hc hA hth hu1 hQ0 hQ
    hlin G hG x hx hdet TT colN p hp hp1 I nu1 nu2 size h1 h2' h3
  obtain ⟨sg, hsg, he⟩ := hS K l linv ph d hlp hu hph hSh (norm_pos_iff.mp hd0) H N0 N1 n c A u th Q2
    h2 hc hA hth hQ0 hQ hlin G hG
  rw [he]
  exact Formalism.DworkPowerSeriesWeights.thmB K ‖(d : K)‖ hd0 hd1 H N0 N1 (jet l ph 2) u hSh.1 hu1 sg hsg x hx hdet TT colN p
    hp hp1 I nu1 nu2 size h1 h2' h3
end Formalism.L2.Th1.G
