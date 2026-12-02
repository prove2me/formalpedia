-- Prove2me | solution 1 for DeGiorgi.moserDecayAlpha_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:36.982226+00:00
-- url     : https://prove2.me/submissions/24e97258-072b-4f3a-9619-314f7adc649a

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_29.hex_a3.Thm_DeGiorgi_C_harnack_nonneg
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426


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
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    moserDecayAlpha A ≤ 1 := by
  unfold moserDecayAlpha
  refine Real.exp_le_one_iff.mpr ?_
  have hnonneg :
      0 ≤ C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2) := by
    exact mul_nonneg (C_harnack_nonneg (d := d) hd) (Real.rpow_nonneg A.1.Λ_nonneg _)
  linarith
end DeGiorgi
