-- Prove2me | solution 1 for DeGiorgi.deGiorgi_energy_estimate_on_concentricBalls_of_posPartApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:30:04.920573+00:00
-- url     : https://prove2.me/submissions/c16f7e0a-b1c4-43f1-8167-b408f0839176

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_fa.hex_bc.Thm_DeGiorgi_deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {x₀ : E} {r s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s) (hr : 0 < r) (hrs : r < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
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
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ r,
        ‖(positivePartSub_memW1pWitness_on_ball hs hu k happroxBallShift).weakGrad x‖ ^ 2
          ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume := by
  let hw_trunc : MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) :=
    positivePartSub_memW1pWitness_on_ball hs hu k happroxBallShift
  change
    ∫ x in Metric.ball x₀ r, ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A * Cη ^ 2 *
        ∫ x in Metric.ball x₀ s, |positivePartSub u k x| ^ 2 ∂volume
  exact
    deGiorgi_energy_estimate_on_concentricBalls_of_ballPosPart
      A hr hrs hsub hu hw_trunc hη hη_nonneg hη_eq_one hη_bound hCη
      hη_grad_bound hη_sub_ball
end DeGiorgi
