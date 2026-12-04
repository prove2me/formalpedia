-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:09:28.498954+00:00
-- url     : https://prove2.me/submissions/a7fb09e2-75af-490a-ae9b-87600750309d

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_a3.hex_32.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
import Theorems.hex_2b.hex_cd.Thm_Formalism_HermitianLatticeCounting_P_hs_nonneg
import Theorems.hex_fb.hex_9f.Thm_P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_hs_mul_right_le_b36bd5bab954
import Theorems.hex_07.hex_92.Thm_P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_hs_nonneg_1a2c98d71290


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
open scoped Matrix.Norms.L2Operator
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution (A h : Matrix (Fin n) (Fin n) ℂ) : wt (A * h) ≤ wt A * ‖h‖ ^ 2 := by
  rw [wt_eq_hs_sq, wt_eq_hs_sq, ← mul_pow]
  exact pow_le_pow_left₀ (UnitaryRecombination.hs_nonneg _) (UnitaryRecombination.hs_mul_right_le A h) 2
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
