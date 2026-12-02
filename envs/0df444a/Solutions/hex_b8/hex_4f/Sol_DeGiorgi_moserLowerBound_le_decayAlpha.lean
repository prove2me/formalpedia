-- Prove2me | solution 1 for DeGiorgi.moserLowerBound_le_decayAlpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:56.656701+00:00
-- url     : https://prove2.me/submissions/a20e377d-ccd2-4273-8826-cd489bb663d1

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_26.hex_ff.Thm_DeGiorgi_C_harnack_le_C_holder_Moser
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
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    Real.exp (-(C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2))) ≤ moserDecayAlpha A := by
  unfold moserDecayAlpha
  refine Real.exp_le_exp.mpr ?_
  have hs_nonneg : 0 ≤ A.1.Λ ^ ((1 : ℝ) / 2) := by
    exact Real.rpow_nonneg A.1.Λ_nonneg _
  have hmul :
      C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2) ≤
        C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2) := by
    exact mul_le_mul_of_nonneg_right (C_harnack_le_C_holder_Moser (d := d)) hs_nonneg
  linarith
end DeGiorgi
