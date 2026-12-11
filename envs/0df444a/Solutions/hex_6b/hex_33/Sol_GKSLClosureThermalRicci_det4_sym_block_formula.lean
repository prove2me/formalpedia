-- Prove2me | solution 1 for GKSLClosureThermalRicci.det4_sym_block_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:05:45.206625+00:00
-- url     : https://prove2.me/submissions/bee96d0a-13d1-47a1-95ed-464fb6ca32e1

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution
    (m00 m01 m02 m03 m11 m22 m23 m33 : Int) :
    det4 m00 m01 m02 m03
         m01 m11 m02 m03
         m02 m02 m22 m23
         m03 m03 m23 m33
    = (m00 * m11 - m01 * m01) * (m22 * m33 - m23 * m23)
      + (m00 + m11 - 2 * m01) * (2 * m02 * m03 * m23 - m02 * m02 * m33 - m03 * m03 * m22) := by
  simp only [det4, det3]
  grind
