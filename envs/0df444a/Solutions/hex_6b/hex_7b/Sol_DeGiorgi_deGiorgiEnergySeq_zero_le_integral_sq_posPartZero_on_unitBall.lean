-- Prove2me | solution 1 for DeGiorgi.deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:37:10.29259+00:00
-- url     : https://prove2.me/submissions/f4b9f55f-c6c0-4bc6-b1eb-ecdfed4172a1

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_12.hex_84.Thm_DeGiorgi_deGiorgiRadius_lt_one
import Theorems.hex_b0.hex_16.Thm_DeGiorgi_positivePartSub_le_posPartZero
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hA0Int :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume) :
    deGiorgiEnergySeq u x₀ lamStar 0 ≤
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
  have hs : Metric.ball x₀ (deGiorgiRadius 0) ⊆ Metric.ball x₀ 1 := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_lt_one 0))
  have hlev_nonneg : 0 ≤ deGiorgiLevel lamStar 0 := by
    dsimp [deGiorgiLevel, deGiorgiTail]
    nlinarith
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (deGiorgiRadius 0),
        |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ≤ |max (u x) 0| ^ 2 := by
    intro x hx
    have hmono : positivePartSub u (deGiorgiLevel lamStar 0) x ≤ max (u x) 0 := by
      exact positivePartSub_le_posPartZero hlev_nonneg x
    have hsmall_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar 0) x :=
      positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ max (u x) 0 := le_max_right _ _
    have hsq :
        (positivePartSub u (deGiorgiLevel lamStar 0) x) ^ 2 ≤
          (max (u x) 0) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hbig_int_small :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume :=
    hposInt.mono_set hs
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
          |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := by
    refine integral_mono_ae hA0Int hbig_int_small ?_
    · refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
      filter_upwards with x hx
      exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |max (u x) 0| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
    exact setIntegral_mono_set hposInt (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    deGiorgiEnergySeq u x₀ lamStar 0
        = ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
            |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume := by
              simp [deGiorgiEnergySeq]
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := hmono_set
end DeGiorgi
