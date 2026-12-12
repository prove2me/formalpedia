-- Prove2me | solution 1 for ChiralCurvatureRectification.poly_hid3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:19:04.176757+00:00
-- url     : https://prove2.me/submissions/ecb30a3b-ceca-4200-8e78-3f474fe5198c

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (s W : Int) :
    (s * s + 2 * (W * W)) ^ 3 - 27 * (s * s * s * s) * (W * W) =
    (W * W - s * s) * (8 * ((W * W) * (W * W)) + 19 * ((s * s) * (W * W)) +
      (s * s) * (W * W - s * s)) := by ring
