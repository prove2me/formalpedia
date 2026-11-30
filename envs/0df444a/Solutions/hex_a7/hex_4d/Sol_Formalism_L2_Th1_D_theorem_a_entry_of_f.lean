-- Prove2me | solution 1 for Formalism.L2.Th1.D.theorem_a_entry_of_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:50:18.386066+00:00
-- url     : https://prove2.me/submissions/2d759e37-0d45-4253-af12-0a771b5c6b1f

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_16.hex_f9.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
import Theorems.hex_93.hex_ff.Thm_Formalism_DworkPowerSeriesWeights_thmAEntryFull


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
theorem _root_.solution : ThmAEntryOfF := by
  intro l _ K0 _ _ _ σ hU j hj F hF be0 hF1 hF2 d N0 N1 _ hd2 hde ι _ _ om oms hO hT hζ U0 Φ hU0
    hΦ0 hΦ TT colN p hp hp1 I nu1 nu2 size h1 h2 h3 a ha hsa hthr δ hδ
  obtain ⟨K1, ζ, be, g, U, hK1, hζ', hbe, hg0, hg, hUi, heq⟩ := CohomologyFunctoriality₂.thetaForm l K0 σ hU j hj F hF
    be0 hF1 hF2 d N0 N1 hd2 hde ι om oms hO hT hζ U0 Φ hU0 hΦ0 hΦ
  rw [heq]
  exact Formalism.DworkPowerSeriesWeights.thmAEntryFull l d N0 N1 hU.2.1 hd2 hde K1 hK1 ζ hζ' be hbe g hg0 hg U hUi (-1)
    (Or.inr rfl) TT colN p hp hp1 I nu1 nu2 size h1 h2 h3 a ha hsa hthr δ hδ
end Formalism.L2.Th1.D
