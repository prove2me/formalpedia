-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.projective_quadric_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:02:14.654336+00:00
-- url     : https://prove2.me/submissions/b0cfefb0-85aa-4736-b1f8-186df7ad274b

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (q cx xa x0 : Int) :
    q - (x0 - cx) * xa = (q + cx * xa) - x0 * xa := by
  grind
