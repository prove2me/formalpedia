-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.beta_infinity_absolute_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:47:01.662457+00:00
-- url     : https://prove2.me/submissions/0bbf7450-7799-40e5-beeb-28a0356d6125

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Theorems.hex_dd.hex_30.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_inCC_five_four
import Theorems.hex_7f.hex_24.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_betaInfAbs_of
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_ef.hex_fc.Thm_Formalism_FourierDecayAlt_P_dilation_jacobian_every_setting
import Theorems.hex_15.hex_79.Thm_Formalism_FourierDecayAlt_P_exists_auxiliary_xi
import Theorems.hex_73.hex_ee.Thm_Formalism_FourierDecayAlt_P_regularised_average_identity
import Theorems.hex_aa.hex_96.Thm_Formalism_FourierDecayAlt_P_regularized_beta_bound_continuity_sesquilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution : BetaInfAbs := by
  intro k r Wp Wq _ _ _ _ _ _ D A F hA hF hI
  obtain ⟨Ξ, hC, hX⟩ := Formalism.FourierDecayAlt.P.exists_auxiliary_xi k r Wp Wq D A hA
  have hRB := Formalism.FourierDecayAlt.P.regularized_beta_bound_continuity_sesquilinear k r Wp Wq D Ξ A hA hC hX
  have hRA := Formalism.FourierDecayAlt.P.regularised_average_identity k r Wp Wq D Ξ A hA hC hX
    (Formalism.FourierDecayAlt.P.dilation_jacobian_every_setting k r Wp Wq D)
  have hF4 := inCC_five_four hF
  exact betaInfAbs_of D A hRB hRA F F hF4 hF4 hI
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
