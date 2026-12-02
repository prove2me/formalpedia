-- Prove2me | solution 1 for DeGiorgi.supersolution_reverseHolder_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:24:03.445849+00:00
-- url     : https://prove2.me/submissions/5ceb4b87-047e-4799-a30e-3c82158280f5

import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Theorems.hex_ab.hex_70.Thm_DeGiorgi_supersolution_preMoser_inverse

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 0 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |(u x)⁻¹| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |(u x)⁻¹| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((C_MoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 + p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume) ^ (1 / p) := by
  exact supersolution_preMoser_inverse hd A hp hr hrs hs1 hu_pos hsuper hpInt
end DeGiorgi
