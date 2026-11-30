-- Prove2me | solution 1 for SphericalGeometry.angle_greatCirclePath
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-27T23:17:08.435207+00:00
-- url     : https://prove2.me/submissions/1aaa60eb-6235-442a-b6f6-3747a3afdb4e

import Definitions.hex_11.hex_7b.Def_spherical_great_circle
import Theorems.hex_24.hex_a0.Thm_SphericalGeometry_inner_greatCirclePath
import Theorems.hex_5f.hex_5b.Thm_SphericalGeometry_norm_greatCirclePath

open SphericalGeometry

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v1 v2 : E) (h1 : ‖v1‖ = 1) (h2 : ‖v2‖ = 1) (ho : inner ℝ v1 v2 = 0)
    (s t : ℝ) (hst : |s - t| ≤ Real.pi) :
    InnerProductGeometry.angle (greatCirclePath v1 v2 s) (greatCirclePath v1 v2 t)
      = |s - t| := by
  unfold InnerProductGeometry.angle
  rw [SphericalGeometry.inner_greatCirclePath v1 v2 h1 h2 ho,
    SphericalGeometry.norm_greatCirclePath v1 v2 h1 h2 ho,
    SphericalGeometry.norm_greatCirclePath v1 v2 h1 h2 ho, mul_one, div_one,
    ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hst]
