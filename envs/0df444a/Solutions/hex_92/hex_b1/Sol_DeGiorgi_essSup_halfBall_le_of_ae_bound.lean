-- Prove2me | solution 1 for DeGiorgi.essSup_halfBall_le_of_ae_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:22.077153+00:00
-- url     : https://prove2.me/submissions/3fa7da2d-e2fa-4370-9935-3360fff4456e

import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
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
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
set_option maxHeartbeats 5000000
set_option maxHeartbeats 5000000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {C : ℝ}
    (h_nonneg : ∀ᵐ x ∂μhalf, 0 ≤ u x)
    (hbound : ∀ᵐ x ∂μhalf, u x ≤ C) :
    essSup u μhalf ≤ C := by
  rw [essSup_eq_sInf]
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    intro b hb
    by_contra hb_nonneg
    have hb_neg : b < 0 := lt_of_not_ge hb_nonneg
    have hs : {x | b < u x} ∈ ae μhalf := by
      filter_upwards [h_nonneg] with x hx
      linarith
    have hs_compl : {x | b < u x}ᶜ ∈ ae μhalf := by
      exact compl_mem_ae_iff.mpr hb
    have hfalse : ∀ᵐ x ∂μhalf, False := by
      filter_upwards [hs, hs_compl] with x hx hx_compl
      exact hx_compl hx
    rw [ae_iff] at hfalse
    have hzero : μhalf Set.univ = 0 := by
      simpa using hfalse
    exact
      (restrict_ball_ne_zero (c := (0 : E)) (r := (1 / 2 : ℝ)) (by norm_num))
        (Measure.measure_univ_eq_zero.mp hzero)
  · simpa [not_le] using (ae_iff.mp hbound)
end DeGiorgi
