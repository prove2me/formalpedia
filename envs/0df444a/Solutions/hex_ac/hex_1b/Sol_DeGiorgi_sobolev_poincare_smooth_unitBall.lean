-- Prove2me | solution 1 for DeGiorgi.sobolev_poincare_smooth_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:37:50.692708+00:00
-- url     : https://prove2.me/submissions/8b3e9960-6791-457b-82bf-e05a81c5ecc5

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Theorems.hex_fe.hex_2a.Thm_DeGiorgi_sobolev_poincare_unitBall
import Theorems.hex_cc.hex_af.Thm_DeGiorgi_norm_fderiv_eq_norm_partials_local


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))
      (volume.restrict (Metric.ball (0 : E) 1)) ≤
    C_sobolevPoincare d p *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  let hw := smooth_memW1pWitness_unitBall (d := d) hp hpd hu
  have hmain := sobolev_poincare_unitBall (d := d) hp hpd hw
  suffices hgrad_eq :
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) =
      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) by
    rw [← hgrad_eq]
    exact hmain
  apply eLpNorm_congr_ae
  filter_upwards with x
  show ‖WithLp.toLp 2 (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))‖ =
    ‖fderiv ℝ u x‖
  exact norm_fderiv_eq_norm_partials_local (d := d).symm
end DeGiorgi
