-- Prove2me | solution 1 for DeGiorgi.add_const_isSupersolution_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:50.127894+00:00
-- url     : https://prove2.me/submissions/33ad656e-1b68-488d-bf0d-900778e9100c

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_f7.hex_15.Thm_DeGiorgi_IsSolution_sub_const_ball
import Theorems.hex_4a.hex_b9.Thm_DeGiorgi_IsSubsolution_sub_const_ball
import Theorems.hex_1b.hex_0a.Thm_DeGiorgi_IsSupersolution_sub_const_ball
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
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsuper : IsSupersolution A.1 u)
    (ε : ℝ) :
    IsSupersolution A.1 (fun x => u x + ε) := by
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    (IsSupersolution.sub_const_ball (d := d) (c := (0 : E)) (r := (1 : ℝ))
      (by norm_num) (A := A.1) (u := u) hsuper (-ε))
end DeGiorgi
