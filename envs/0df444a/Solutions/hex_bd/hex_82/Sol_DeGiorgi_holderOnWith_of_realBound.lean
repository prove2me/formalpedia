-- Prove2me | solution 1 for DeGiorgi.holderOnWith_of_realBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:58.992105+00:00
-- url     : https://prove2.me/submissions/f99f6fa1-6fb1-4d3a-9e6c-928cf7bec0d9

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {v : E → ℝ} {s : Set E} {K α : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hbound : ∀ x ∈ s, ∀ y ∈ s, |v x - v y| ≤ K * ‖x - y‖ ^ α) :
    HolderOnWith ⟨K, hK⟩ ⟨α, hα⟩ v s := by
  intro x hx y hy
  have hxy := hbound x hx y hy
  have hmain : edist (v x) (v y) ≤ ENNReal.ofReal K * edist x y ^ α := by
    have hxy' : ENNReal.ofReal |v x - v y| ≤ ENNReal.ofReal (K * ‖x - y‖ ^ α) :=
      ENNReal.ofReal_le_ofReal hxy
    calc
      edist (v x) (v y) = ENNReal.ofReal |v x - v y| := by
        rw [edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (K * ‖x - y‖ ^ α) := hxy'
      _ = ENNReal.ofReal K * ENNReal.ofReal (‖x - y‖ ^ α) := by
            rw [ENNReal.ofReal_mul hK]
      _ = ENNReal.ofReal K * edist x y ^ α := by
            rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα]
  rw [ENNReal.ofReal_eq_coe_nnreal (x := K) hK] at hmain
  exact hmain
end DeGiorgi
