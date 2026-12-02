-- Prove2me | solution 1 for P2M_DeGiorgi_C_crossover__spec_913f4e45362d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:15.742167+00:00
-- url     : https://prove2.me/submissions/f7be8750-78f0-44db-800d-7bd9f8e1db0e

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
theorem _root_.solution :
    1 ≤ C_crossover' (d := d) ∧
    ∀ (_hd : 2 < (d : ℝ))
      (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
      {u : E → ℝ}
      (_hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
      (_hsuper : IsSupersolution A.1 u),
      (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
          |u x| ^ (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) ∂volume) *
        (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
          |u x| ^ (-(c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2))) ∂volume) ≤ C_crossover' d :=
  Classical.choose_spec (crossover_product_bound_exists (d := d))
end DeGiorgi
