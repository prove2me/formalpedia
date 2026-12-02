-- Prove2me | solution 1 for P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:01.71761+00:00
-- url     : https://prove2.me/submissions/5de9cc23-5f68-4369-90ca-b48ebca1311d

import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Definitions.hex_8b.hex_6d.Def_DeGiorgi_Crossover_ProductBound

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
theorem _root_.solution : 1 ≤ C_crossover' (d := d) :=
  (Classical.choose_spec (crossover_product_bound_exists (d := d))).1
end DeGiorgi
