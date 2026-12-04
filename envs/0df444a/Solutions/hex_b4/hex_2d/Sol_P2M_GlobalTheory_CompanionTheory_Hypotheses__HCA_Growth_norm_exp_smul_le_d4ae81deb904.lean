-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_norm_exp_smul_le_d4ae81deb904
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:21:03.340584+00:00
-- url     : https://prove2.me/submissions/4c62afe5-2ee7-4a56-9f55-647b94360d5e

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_5d.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_hs_le_mnorm_9a383c41d13b
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_31.hex_e9.Thm_P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_opNorm_le_hs_b2250fdb08b7
import Theorems.hex_f8.hex_29.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_le__aa1051244721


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
theorem _root_.solution (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    ‖NormedSpace.exp (t • X)‖ ≤ Real.exp (|t| * mnorm X) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : NormOneClass (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨by rw [← l2_opNorm_toEuclideanCLM, map_one]; exact norm_one⟩
  refine (PI.IwaMeasEx.Gauge.ZetaZeros.norm_exp_le' _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((UnitaryRecombination.opNorm_le_hs X).trans (hs_le_mnorm X)) (abs_nonneg _)
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
