-- Prove2me | solution 1 for DeGiorgi.super_fderiv_norm_zero_outside_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:12:57.555205+00:00
-- url     : https://prove2.me/submissions/cd34b1f0-865b-4528-9380-9f126f73e369

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_c1.hex_00.Thm_DeGiorgi_superFderivVec_apply
import Theorems.hex_a9.hex_df.Thm_DeGiorgi_super_norm_fderivVec_eq_norm_fderiv

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by
  have hvec_zero : superFderivVec f x = 0 := by
    ext i
    rw [superFderivVec_apply]
    exact fderiv_apply_zero_outside_of_tsupport_subset
      (Ω := tsupport f) (hf := hf) (hsub := subset_rfl) hx i
  rw [← super_norm_fderivVec_eq_norm_fderiv (η := f) (x := x), hvec_zero, norm_zero]
end DeGiorgi
