-- Prove2me | solution 1 for DeGiorgi.super_norm_fderiv_eq_norm_partials
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:07:42.191696+00:00
-- url     : https://prove2.me/submissions/58f2ed6e-cd4f-4dbf-82ce-8adb647fa9bf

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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} {x : E} :
    ‖fderiv ℝ f x‖ =
      ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  have hv :
      v = WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    have hv_map : (InnerProductSpace.toDual ℝ E) v = fderiv ℝ f x := by
      simp [v]
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ E) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hv_map]
      _ = (WithLp.toLp 2
            (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i := by
        rfl
  calc
    ‖fderiv ℝ f x‖ = ‖v‖ := by
      change ‖fderiv ℝ f x‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)‖
      exact (((InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ f x))).symm
    _ = ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by
          rw [hv]
end DeGiorgi
