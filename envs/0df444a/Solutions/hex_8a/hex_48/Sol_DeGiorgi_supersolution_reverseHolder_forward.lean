-- Prove2me | solution 1 for DeGiorgi.supersolution_reverseHolder_forward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:23:59.995253+00:00
-- url     : https://prove2.me/submissions/9ffceb9f-9c21-4ef9-a4fc-d046a9e7fdd6

import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Theorems.hex_9c.hex_03.Thm_DeGiorgi_supersolution_preMoser_forward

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
    (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |u x| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |u x| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((C_MoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 - p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume) ^ (1 / p) := by
  exact supersolution_preMoser_forward hd A hp hp1 hr hrs hs1 hu_pos hsuper hpInt
end DeGiorgi
