-- Prove2me | solution 1 for ChiralCurvatureRectification.poly_cube_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:18:36.367876+00:00
-- url     : https://prove2.me/submissions/bf62c008-ff90-430c-a030-aeee25b8d48a

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (a : Int) : a ^ 3 = a * a * a := by ring
