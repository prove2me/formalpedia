-- Prove2me | solution 1 for DeGiorgi.abs_fderiv_apply_le_norm_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:14:31.02646+00:00
-- url     : https://prove2.me/submissions/3e0a6ede-8a9c-4608-a5b6-9529c1e47c5e

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_77.hex_ac.Thm_DeGiorgi_super_norm_fderiv_eq_norm_partials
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
    {f : E → ℝ} {x : E} (i : Fin d) :
    |(fderiv ℝ f x) (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := by
  calc
    |(fderiv ℝ f x) (EuclideanSpace.single i 1)|
        = |(WithLp.toLp 2
            (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i| := by
              simp
    _ ≤ ‖WithLp.toLp 2
          (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))‖ := by
            simpa [Real.norm_eq_abs] using
              (PiLp.norm_apply_le
                (WithLp.toLp 2
                  (fun j => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i)
    _ = ‖fderiv ℝ f x‖ := by
          rw [← super_norm_fderiv_eq_norm_partials (d := d) (f := f) (x := x)]
end DeGiorgi
