-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_self_6bd83e7994aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:32.116313+00:00
-- url     : https://prove2.me/submissions/2b2b9272-399f-462e-9861-355dd2e5809e

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr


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
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure G} {φ B : G → ℝ} {ρ : G → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution (x : H) : avgForm μ φ ρ x x = ((∫ g, φ g * ‖ρ g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [avgForm, ← integral_complex_ofReal]
  congr 1
  funext g
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
