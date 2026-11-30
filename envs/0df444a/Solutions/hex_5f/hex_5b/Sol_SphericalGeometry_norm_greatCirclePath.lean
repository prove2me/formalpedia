-- Prove2me | solution 1 for SphericalGeometry.norm_greatCirclePath
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-27T23:15:29.470703+00:00
-- url     : https://prove2.me/submissions/a3076bd1-2d44-4cf4-aa91-4ab60c39c01b

import Definitions.hex_11.hex_7b.Def_spherical_great_circle
import Theorems.hex_24.hex_a0.Thm_SphericalGeometry_inner_greatCirclePath

open SphericalGeometry

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v1 v2 : E) (h1 : ‖v1‖ = 1) (h2 : ‖v2‖ = 1) (ho : inner ℝ v1 v2 = 0) (s : ℝ) :
    ‖greatCirclePath v1 v2 s‖ = 1 := by
  have := SphericalGeometry.inner_greatCirclePath v1 v2 h1 h2 ho s s
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (greatCirclePath v1 v2 s)]
