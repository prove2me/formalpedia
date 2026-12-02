-- Prove2me | solution 1 for DeGiorgi.ballAverage_mem_Icc_of_ae_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:02:15.714291+00:00
-- url     : https://prove2.me/submissions/caca1610-9fdf-4185-94cc-0f810ee0c143

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_be.hex_19.Thm_DeGiorgi_restrict_ball_ne_zero
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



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
    {u : E → ℝ} {c : E} {r m M : ℝ}
    (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball c r) volume)
    (hm : ∀ᵐ z ∂ ballMeasure c r, m ≤ u z)
    (hM : ∀ᵐ z ∂ ballMeasure c r, u z ≤ M) :
    m ≤ ⨍ z in Metric.ball c r, u z ∂volume ∧
      ⨍ z in Metric.ball c r, u z ∂volume ≤ M := by
  have hmem : ∀ᵐ z ∂ ballMeasure c r, u z ∈ Set.Icc m M := by
    filter_upwards [hm, hM] with z hmz hMz
    exact ⟨hmz, hMz⟩
  have havg :
      (⨍ z in Metric.ball c r, u z ∂volume) ∈ Set.Icc m M := by
    refine Convex.set_average_mem (hs := convex_Icc m M) isClosed_Icc ?_ ?_ hmem hu_int
    · simpa [ballMeasure] using restrict_ball_ne_zero (c := c) (r := r) hr
    · simpa using (measure_ball_lt_top (μ := volume) (x := c) (r := r)).ne
  exact havg
end DeGiorgi
