-- Prove2me | solution 2 for ChiralCurvatureRectification.poly_cube_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:36:22.775293+00:00
-- url     : https://prove2.me/submissions/21632cc4-9d69-469c-90ad-86ba657b7f2c

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (a : Int) : a ^ 3 = a * a * a := by grind
