-- Prove2me | solution 1 for DeGiorgi.crossover_abs_rpow_neg_eq_abs_inv_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:56.247665+00:00
-- url     : https://prove2.me/submissions/269c41ae-53a4-4ece-81f1-76069b89d431

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    {a p : ℝ} (ha : 0 < a) :
    |a| ^ (-p) = |a⁻¹| ^ p := by
  rw [abs_of_pos ha, abs_of_pos (inv_pos.mpr ha)]
  calc
    a ^ (-p) = (a ^ p)⁻¹ := by
      rw [Real.rpow_neg ha.le]
    _ = (a⁻¹) ^ p := by
      rw [← Real.inv_rpow ha.le]
end DeGiorgi
