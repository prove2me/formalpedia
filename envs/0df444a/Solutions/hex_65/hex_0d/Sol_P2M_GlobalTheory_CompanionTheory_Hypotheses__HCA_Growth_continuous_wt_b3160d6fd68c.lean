-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:08:21.739798+00:00
-- url     : https://prove2.me/submissions/bbd922cd-2939-4c7d-8856-1fd253511298

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution : Continuous (wt : Matrix (Fin n) (Fin n) ℂ → ℝ) :=
  Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace)
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
