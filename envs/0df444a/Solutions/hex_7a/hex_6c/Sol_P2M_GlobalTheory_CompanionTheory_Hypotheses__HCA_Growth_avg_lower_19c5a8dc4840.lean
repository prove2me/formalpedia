-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_lower_19c5a8dc4840
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:08:15.43303+00:00
-- url     : https://prove2.me/submissions/3e3e427c-eeda-49b1-81b2-a26bf2a1e680

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_98.hex_74.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_self_6bd83e7994aa
import Theorems.hex_6a.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_integrable_sq_366e6a009aff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
variable (hφ : Continuous φ) (hφ0 : ∀ g, 0 < φ g) (hρ : ∀ v, Continuous fun g => ρ g v)
  (hB : Integrable B μ) (hb : ∀ g x y, φ g * (‖ρ g x‖ * ‖ρ g y‖) ≤ B g * (‖x‖ * ‖y‖))
include hφ hφ0 hρ hB hb
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution (hφI : Integrable φ μ) {S : Set G} (hS : MeasurableSet S) {D : ℝ} (hD : 0 < D)
    (hDS : ∀ g ∈ S, ∀ x, ‖x‖ ≤ D * ‖ρ g x‖) (x : H) :
    (∫ g in S, φ g ∂μ) / D ^ 2 * ‖x‖ ^ 2 ≤ (avgForm μ φ ρ x x).re := by
  have hI := integrable_sq hφ hφ0 hρ hB hb x
  rw [avg_self, Complex.ofReal_re]
  calc (∫ g in S, φ g ∂μ) / D ^ 2 * ‖x‖ ^ 2 = ∫ g in S, φ g * (‖x‖ ^ 2 / D ^ 2) ∂μ := by
        rw [integral_mul_const]; ring
    _ ≤ ∫ g in S, φ g * ‖ρ g x‖ ^ 2 ∂μ := by
        refine setIntegral_mono_on (hφI.integrableOn.mul_const _) hI.integrableOn hS fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hφ0 g).le
        rw [div_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (norm_nonneg _) (hDS g hg x) 2
        rw [mul_pow] at this
        linarith
    _ ≤ ∫ g, φ g * ‖ρ g x‖ ^ 2 ∂μ :=
        setIntegral_le_integral hI (.of_forall fun g => mul_nonneg (hφ0 g).le (sq_nonneg _))
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
