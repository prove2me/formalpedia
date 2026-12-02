-- Prove2me | solution 1 for DeGiorgi.superExactInv_rhs_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:15:24.610298+00:00
-- url     : https://prove2.me/submissions/33f64eb6-9847-4356-ade6-7657db9fd2c4

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_a5.hex_e5.Thm_DeGiorgi_superExactShiftPow_tendsto_rpow_of_pos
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
set_option maxHeartbeats 200000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto (fun n : ℕ => superExactShiftPow (superEpsSeq n) (-p) (u x))
      Filter.atTop (nhds (|(u x)⁻¹| ^ p)) := by
  have hpow :=
    superExactShiftPow_tendsto_rpow_of_pos (a := -p) (t := u x) hux
  have hpow_eq : (u x) ^ (-p) = |(u x)⁻¹| ^ p := by
    rw [abs_of_pos (inv_pos.mpr hux)]
    rw [show (-p : ℝ) = -p by ring, Real.rpow_neg hux.le]
    rw [Real.inv_rpow hux.le]
  simpa [hpow_eq] using hpow
end DeGiorgi
