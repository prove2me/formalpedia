-- Prove2me | solution 1 for DeGiorgi.moserRepresentative_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:09:01.76045+00:00
-- url     : https://prove2.me/submissions/4816e19f-59c5-4fc9-8ecc-1dd4d9545adc

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_1e.hex_3a.Thm_DeGiorgi_solution_integrableOn_unitBall
import Theorems.hex_54.hex_0a.Thm_DeGiorgi_tendsto_moserDyadicAverageLimit
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_7f.hex_74.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_closedBall_half
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_1e.hex_39.Thm_DeGiorgi_setAverage_closedBall_eq_ball_of_pos
import Theorems.hex_43.hex_13.Thm_DeGiorgi_tendsto_dyadic_radius_nhdsWithin_zero
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume) :
    moserRepresentative u =ᵐ[μ1] u := by
  classical
  let outer : Set E := Metric.ball (0 : E) 1
  let inner : Set E := Metric.ball (0 : E) (1 / 2 : ℝ)
  let ρ : ℝ := (1 / 4 : ℝ)
  let f : E → ℝ := outer.indicator u
  have hρ : 0 < ρ := by norm_num [ρ]
  have houter_int : IntegrableOn u outer volume :=
    solution_integrableOn_unitBall (d := d) A hsol
  have hf_int : Integrable f volume := houter_int.integrable_indicator measurableSet_ball
  have hdiff_ae :
      ∀ᵐ x ∂volume,
        Tendsto (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          atTop (nhds (f x)) := by
    filter_upwards
        [((IsUnifLocDoublingMeasure.vitaliFamily (μ := volume) (K := 0)).ae_tendsto_average
          hf_int.locallyIntegrable)] with x hdx
    exact Tendsto.comp hdx <|
      IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (μ := volume) (K := 0)
        (fun _ : ℕ => x) (fun n : ℕ => ρ / (2 : ℝ) ^ n)
        (tendsto_dyadic_radius_nhdsWithin_zero hρ)
        (Eventually.of_forall fun n => by
          exact Metric.mem_closedBall_self (x := x) (by positivity))
  have hinner_eq_ae :
      ∀ᵐ x ∂volume.restrict inner, dyadicBallAverageLimit u x ρ = u x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hdiff_ae] with x hdx hx_inner
    have hx_outer : x ∈ outer := by
      exact Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx_inner
    have hx_closed : x ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) := by
      exact Metric.mem_closedBall.2 (le_of_lt (by simpa using hx_inner))
    have hlimit_u :
        Tendsto (dyadicBallAverage u x ρ) atTop (nhds (dyadicBallAverageLimit u x ρ)) :=
      tendsto_moserDyadicAverageLimit (d := d) hd A hp₀ hsol hInt hx_inner
    have hclosed_to_u :
        Tendsto (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          atTop (nhds (u x)) := by
      simpa [f, outer, hx_outer] using hdx
    have hclosed_eq :
        (fun n : ℕ => ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume)
          =ᶠ[atTop] dyadicBallAverage u x ρ := by
      refine Eventually.of_forall fun n => ?_
      have hrn_nonneg : 0 ≤ ρ / (2 : ℝ) ^ n := by positivity
      have hrn_quarter : ρ / (2 : ℝ) ^ n ≤ (1 / 4 : ℝ) := by
        calc
          ρ / (2 : ℝ) ^ n ≤ ρ := by
            exact div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          _ = (1 / 4 : ℝ) := by rfl
      have hclosedsub :
          Metric.closedBall x (ρ / (2 : ℝ) ^ n) ⊆ outer :=
        closedBall_subset_unitBall_of_mem_closedBall_half hx_closed hrn_nonneg hrn_quarter
      calc
        ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), f y ∂volume
            = ⨍ y in Metric.closedBall x (ρ / (2 : ℝ) ^ n), u y ∂volume := by
                apply MeasureTheory.setAverage_congr_fun Metric.isClosed_closedBall.measurableSet
                exact Eventually.of_forall fun z hz => by
                  simp [f, outer, hclosedsub hz]
        _ = ⨍ y in Metric.ball x (ρ / (2 : ℝ) ^ n), u y ∂volume := by
              exact setAverage_closedBall_eq_ball_of_pos x (by positivity)
        _ = dyadicBallAverage u x ρ n := by
              simp [dyadicBallAverage]
    have hdyad_to_u :
        Tendsto (dyadicBallAverage u x ρ) atTop (nhds (u x)) :=
      Tendsto.congr' hclosed_eq hclosed_to_u
    exact tendsto_nhds_unique hlimit_u hdyad_to_u
  show ∀ᵐ x ∂ volume.restrict outer, moserRepresentative u x = u x
  rw [ae_restrict_iff' measurableSet_ball] at hinner_eq_ae
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hinner_eq_ae] with x hx hx_outer
  by_cases hx_half : x ∈ inner
  · unfold moserRepresentative
    rw [if_pos hx_half]
    exact hx hx_half
  · unfold moserRepresentative
    rw [if_neg hx_half]
end DeGiorgi
