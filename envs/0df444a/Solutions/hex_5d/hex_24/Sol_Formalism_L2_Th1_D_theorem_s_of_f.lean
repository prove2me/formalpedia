-- Prove2me | solution 1 for Formalism.L2.Th1.D.theorem_s_of_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:30.39842+00:00
-- url     : https://prove2.me/submissions/4a138b96-9d06-4231-8ea7-08f1e60e6f7f

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_15.hex_6e.Thm_Formalism_L2_Th1_D_omega_integral_criterion
import Theorems.hex_f9.hex_52.Thm_Formalism_InvariantFactorPaths_G7_Top_thmSFull
import Theorems.hex_61.hex_9c.Thm_Formalism_L2_Th1_D_betaHypOfF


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
namespace Formalism.L2.Th1.D
theorem _root_.solution : ThmSOfF := by
  intro K0 K _ _ _ _ _ _ _ j p ν r0 r1 _ σ hj hU hζ F hF be hF1 hF2
  obtain ⟨c, hc, hcc, h⟩ := Formalism.InvariantFactorPaths.G7.Top.thmSFull K0 K j p ν r0 r1 σ hj hU hζ F hF be
    (betaHypOfF K0 p σ hU F be hF1 hF2)
  refine ⟨c, hc, hcc, ?_⟩
  intro om oms ϖ μ U0 Φ hϖ hO hT hμ0 hμ hU0 hΦ0 hΦ
  exact h _ _ ϖ μ U0 Φ hϖ (omega_integral_criterion K0 K p ν σ j hU hj om oms hO hT) hμ0 hμ hU0 hΦ0 hΦ
end Formalism.L2.Th1.D
