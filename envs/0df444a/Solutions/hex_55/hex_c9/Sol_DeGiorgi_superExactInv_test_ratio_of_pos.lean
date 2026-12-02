-- Prove2me | solution 1 for DeGiorgi.superExactInv_test_ratio_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:53.97948+00:00
-- url     : https://prove2.me/submissions/7d387438-7ae3-4cf8-9532-47c88f227609

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_a9.hex_a4.Thm_DeGiorgi_superExactInv_test_ratio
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
    {u : E → ℝ} {ε p : ℝ} {x : E}
    (hε : 0 < ε) (hp : 0 < p) (hux : 0 < u x) :
    |superExactShiftPow ε (-(1 + p)) (u x)| ^ 2 /
        (-(deriv (superExactShiftReg ε (-(1 + p))) (u x))) =
      superExactShiftPow ε (-p) (u x) / (1 + p) := by
  have hbase :=
    superExactInv_test_ratio (ε := ε) (p := p) (t := u x) hε hp hux
  have hpow_eq :
      (ε + u x) ^ (-p) = superExactShiftPow ε (-p) (u x) := by
    symm
    rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -p) hε hux.le]
  simpa [hpow_eq] using hbase
end DeGiorgi
