-- Prove2me | solution 1 for DeGiorgi.deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_posPartApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:31:12.894897+00:00
-- url     : https://prove2.me/submissions/b141ad0d-4b90-4966-8704-19e7c138eaee

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_c6.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_nonneg
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_b5.hex_2d.Thm_DeGiorgi_deGiorgi_energy_estimate_on_concentricBalls_of_posPartApprox
import Theorems.hex_fa.hex_dc.Thm_DeGiorgi_deGiorgi_preiter_of_energy
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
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
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallTheta :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - θ)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob *
          (∫ x in Metric.ball x₀ r,
            ‖(positivePartSub_memW1pWitness_on_ball hs hu θ happroxBallTheta).weakGrad x‖ ^ 2
              ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let hwTheta : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s) :=
    positivePartSub_memW1pWitness_on_ball hs hu θ happroxBallTheta
  have hθ_int :
      Integrable (fun x => |positivePartSub u θ x| ^ 2)
        (volume.restrict (Metric.ball x₀ s)) := by
    simpa [pow_two] using hwTheta.memLp.integrable_sq
  have hIθ_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have henergy :
      ∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by
    change
      ∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * ellipticityRatio A * Cη ^ 2) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume
    exact
      deGiorgi_energy_estimate_on_concentricBalls_of_posPartApprox
        A hs hr hrs hsub hu happroxBallTheta hη hη_nonneg hη_eq_one
        hη_bound hCη hη_grad_bound hη_sub_ball
  have hsob' :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
    change
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwTheta.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))
    exact hsob
  exact
    deGiorgi_preiter_of_energy
      (μ := volume.restrict (Metric.ball x₀ s))
      hd hθl hCsob
      (by
        have hRatio_nonneg : 0 ≤ ellipticityRatio A := A.ellipticityRatio_nonneg
        have hCη_sq_nonneg : 0 ≤ Cη ^ 2 := sq_nonneg Cη
        nlinarith)
      hIθ_nonneg hθ_int
      hsob' henergy
      (by rfl)
end DeGiorgi
