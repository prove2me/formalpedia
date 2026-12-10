-- Prove2me | solution 1 for GaussianEllipticWickTuran.krein_srg_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:05:31.23815+00:00
-- url     : https://prove2.me/submissions/8a501c3e-5069-4d5f-a478-b9dd8dcc428c

import Mathlib.Tactic.Ring
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (r s_abs : Int) :
    let d : Int := r * s_abs + s_abs - r
    (s_abs - 1) * (2 * r * s_abs + s_abs - d) = r * ((s_abs - 1) * (s_abs + 1)) ∧
    (d - s_abs) * (r + 1) ^ 2 = r * ((s_abs - 1) * (r + 1) ^ 2) := by
  intro d
  constructor <;> simp only [d] <;> ring
