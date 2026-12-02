-- Prove2me | solution 1 for DeGiorgi.essSup_sub_const_add_ballMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:40.497854+00:00
-- url     : https://prove2.me/submissions/1c962199-b79a-4cdb-97d4-789073df54c2

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_a1.hex_12.Thm_DeGiorgi_essSup_add_const_of_bdd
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {c : E} {r m δ : ℝ}
    (hμ : ballMeasure c r ≠ 0)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u) :
    essSup (fun z => u z - m + δ) (ballMeasure c r) =
      essSup u (ballMeasure c r) - m + δ := by
  have hshift :=
    essSup_add_const_of_bdd
      (μ := ballMeasure c r) hμ (-m + δ) hu_bdd_below hu_bdd_above
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hshift
end DeGiorgi
