-- Prove2me | solution 1 for WoodallTropicalFarkas.three_corner_chain_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:50:42.14638+00:00
-- url     : https://prove2.me/submissions/8ab6ddf8-9804-4640-aac2-deafcf4afa56

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m00 m01 m02 m03 m10 m11 m12 m13 m30 m31 m32 m33 : Int)
    (n0 n1 n3 : Int)
    (c00 c01 c02 c10 c11 c12 c30 c31 c32 : Int)
    (b0 b1 b2 b3 rho : Int)
    (hc0 : c00 + c10 + c30 = rho)
    (hc1 : c01 + c11 + c31 = rho)
    (hc2 : c02 + c12 + c32 = rho)
    (hs0 : m00 + m01 + m02 + m03 = 3 * n0 + 4 * (c00 + c01 + c02))
    (hs1 : m10 + m11 + m12 + m13 = 3 * n1 + 4 * (c10 + c11 + c12))
    (hs3 : m30 + m31 + m32 + m33 = 3 * n3 + 4 * (c30 + c31 + c32))
    (ht0 : m00 + m10 + m30 = 3 * b0)
    (ht1 : m01 + m11 + m31 = 3 * b1)
    (ht2 : m02 + m12 + m32 = 3 * b2)
    (ht3 : m03 + m13 + m33 = 3 * b3) :
    3 * ((m10 + m12 + m30 + m31 + m32) + (b1 + b2 + 2 * b3) - (n1 + 2 * n3)
         - (2 * c10 + c11 + c12 + 3 * c30 + 3 * c31 + 2 * c32)) =
    ((n0 + c00 + 2 * c01 + c02) + (n1 + c10 + 2 * c11 + c12) - (b0 + b1) + (m30 + m31))
    + ((n0 + 2 * c00 + c01 + c02) + (n3 + 2 * c30 + c31 + c32) - (b0 + b3) + (m10 + m13))
    + ((n1 + c10 + c11 + 2 * c12) + (n3 + c30 + c31 + 2 * c32) - (b1 + b3) + (m01 + m03))
    - rho
    + (m03 + m10 + m31 + c00 + c11 + c32)
    + (b2 + 2 * m12 + m32) := by
  omega
