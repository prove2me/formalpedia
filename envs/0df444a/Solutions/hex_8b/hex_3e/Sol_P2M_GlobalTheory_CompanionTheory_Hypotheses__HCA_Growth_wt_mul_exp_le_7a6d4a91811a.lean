-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:49.095425+00:00
-- url     : https://prove2.me/submissions/71b7d306-831d-46f3-915e-d56dfbfafaa9

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_a3.hex_32.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_eq_hs_sq_05829b3ff7fc
import Theorems.hex_80.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_le_4611b16e014f
import Theorems.hex_b4.hex_2d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (hn : 0 < n) (A X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    wt (A * NormedSpace.exp (t • X)) ≤ wt A * Real.exp (2 * (|t| * mnorm X)) := by
  open scoped Matrix.Norms.L2Operator in
  refine (wt_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_smul_le hn X t) 2
  · rw [wt_eq_hs_sq]; positivity
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
