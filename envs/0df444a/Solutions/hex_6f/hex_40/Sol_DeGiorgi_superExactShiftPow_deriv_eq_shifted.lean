-- Prove2me | solution 1 for DeGiorgi.superExactShiftPow_deriv_eq_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:17:31.932352+00:00
-- url     : https://prove2.me/submissions/093d1107-e29c-4981-ad3b-6f66890a9bb8

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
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
namespace DeGiorgi
theorem _root_.solution
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (superExactShiftPow ε a) t = a * (ε + t) ^ (a - 1) := by
  have hbase :
      HasDerivAt (superExactShiftPow ε a) (a * (ε + t) ^ (a - 1)) t := by
    have hreg :=
      superExactShiftReg_hasDerivAt_shifted (ε := ε) (a := a) hε ht
    have hpow :
        HasDerivAt (fun y => superExactShiftReg ε a y + ε ^ a)
          (a * (ε + t) ^ (a - 1)) t :=
      hreg.add_const (ε ^ a)
    have hfun : (fun y => superExactShiftReg ε a y + ε ^ a) = superExactShiftPow ε a := by
      ext y; simp [superExactShiftReg]
    rwa [hfun] at hpow
  exact hbase.deriv
end DeGiorgi
