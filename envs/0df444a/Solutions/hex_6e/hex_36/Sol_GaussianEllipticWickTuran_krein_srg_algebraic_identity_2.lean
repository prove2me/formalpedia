-- Prove2me | solution 2 for GaussianEllipticWickTuran.krein_srg_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:07:10.379939+00:00
-- url     : https://prove2.me/submissions/0521248b-a647-46c4-84a8-8ef2398f2a2e

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (r s_abs : Int) :
    let d : Int := r * s_abs + s_abs - r
    (s_abs - 1) * (2 * r * s_abs + s_abs - d) = r * ((s_abs - 1) * (s_abs + 1)) ∧
    (d - s_abs) * (r + 1) ^ 2 = r * ((s_abs - 1) * (r + 1) ^ 2) := by
  dsimp only
  constructor
  · have h1 : 2 * r * s_abs + s_abs - (r * s_abs + s_abs - r) = r * (s_abs + 1) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 r s_abs]; omega
    rw [h1, Int.mul_left_comm (s_abs - 1) r (s_abs + 1)]
  · have h2 : r * s_abs + s_abs - r - s_abs = r * (s_abs - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [h2, Int.mul_assoc r (s_abs - 1) ((r + 1) ^ 2)]
