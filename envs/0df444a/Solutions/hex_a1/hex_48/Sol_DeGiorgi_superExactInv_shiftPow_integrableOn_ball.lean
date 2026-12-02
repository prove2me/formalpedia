-- Prove2me | solution 1 for DeGiorgi.superExactInv_shiftPow_integrableOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:10:15.058198+00:00
-- url     : https://prove2.me/submissions/abdbdf0e-f441-4da1-8b02-953aa4112bd1

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_3e.hex_7b.Thm_DeGiorgi_superExactInv_pow_abs_le_global
import Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hp : 0 ≤ p) (_hs : 0 < s)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s)) :
    IntegrableOn (fun x => superExactShiftPow ε (-p) (u x))
      (Metric.ball (0 : E) s) volume := by
  have h_int :
      IntegrableOn (fun x => superExactShiftPow ε (-p) (u x))
        Set.univ (volume.restrict (Metric.ball (0 : E) s)) := by
    apply Measure.integrableOn_of_bounded (M := (ε / 2) ^ (-p))
    · simpa using (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := s)).ne
    · exact
        (superExactShiftPow_comp_aemeasurable
          (Ω := Metric.ball (0 : E) s) (u := u) (ε := ε) (a := -p) hε hu).aestronglyMeasurable
    · filter_upwards with x
      have hbound :=
        superExactInv_pow_abs_le_global (ε := ε) (p := p) (t := u x) hε hp
      have hfx_nonneg : 0 ≤ superExactShiftPow ε (-p) (u x) :=
        superExactShiftPow_nonneg (ε := ε) (a := -p) hε
      have hM_nonneg : 0 ≤ (ε / 2) ^ (-p) := by
        exact Real.rpow_nonneg (by positivity) _
      simpa [Real.norm_eq_abs, abs_of_nonneg hfx_nonneg, abs_of_nonneg hM_nonneg] using hbound
  simpa [IntegrableOn] using h_int
end DeGiorgi
