-- Prove2me | solution 1 for TuzaStrongInduction.thm20_master_one_step_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:37:38.813675+00:00
-- url     : https://prove2.me/submissions/78c4474b-adff-4137-b1af-82420e4f152a

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction
import Theorems.hex_9c.hex_96.Thm_TuzaStrongInduction_thm19_parametric_farkas_algebraic_identity

namespace TuzaStrongInduction

private theorem mul_le_of_nonneg_left {c x y : Int} (hc : 0 ≤ c) (hxy : x ≤ y) :
    c * x ≤ c * y :=
  Int.mul_le_mul_of_nonneg_left hxy hc

end TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (P : TuzaParams) (p q : Int)
    (hp : 3 * p < 20 * q) (V : ValidSystem P p q) :
    16 * (85 * q - 9 * p) * P.tau ≤ 36 * (105 * q - 11 * p) * P.n := by
  have hq : 0 < q := V.hq_pos
  have hw0  : 0 ≤ 12 * (107 * q - 9 * p) := by omega
  have hw2  : 0 ≤ 12 * q := by omega
  have hw3  : 0 ≤ 36 * (20 * q - 3 * p) := by omega
  have hw4  : 0 ≤ 36 * (22 * q - 3 * p) := by omega
  have hw8  : (0 : Int) ≤ 60 := by omega
  have hw9  : (0 : Int) ≤ 16 := by omega
  have hs11 : 0 ≤ 864 * (8 * q - p) := by omega
  have hs20 : 0 ≤ 72 * q := by omega
  have hs25 : 0 ≤ 28 * q := by omega
  have hs26 : 0 ≤ 60 * q := by omega
  have hs27 : 0 ≤ 36 * q := by omega
  have hsd  : 0 ≤ 216 * (7 * q - p) := by omega
  have h0  := mul_le_of_nonneg_left hw0 (show P.tau + P.a - 3 * P.n ≤ 0 by have := V.I1; omega)
  have h2  := mul_le_of_nonneg_left hw2 (show 32 * P.tau - 48 * P.n - 80 * P.a - 48 * P.b + 32 * P.cb - 8 * P.h1b - 3 * P.mruinb ≤ 0 by have := V.I2big; omega)
  have h3  := mul_le_of_nonneg_left hw3 (show P.tau - 3 * P.a - 3 * P.m + P.c + P.d ≤ 0 by have := V.I3; omega)
  have h4  := mul_le_of_nonneg_left hw4 (show P.tau - 3 * P.a - 3 * P.m + 2 * P.c - P.h1 - P.k_old ≤ 0 by have := V.I3star; omega)
  have h5  := mul_le_of_nonneg_left hw4 (show P.tau - 3 * P.a - 3 * P.m + P.b - 3 * P.c + 2 * P.d - P.r + P.h ≤ 0 by have := V.I4a; omega)
  have h8  := mul_le_of_nonneg_left hw8 (show q * P.tau - 3 * q * P.a - (2 * q - p) * P.b - p * P.m - q * (3 * P.cb - 2 * P.db + P.rb - P.hb) ≤ 0 by have := V.I4a_ind; omega)
  have h9  := mul_le_of_nonneg_left hw9 (show 3 * q * P.tau - 9 * q * P.a - 3 * (2 * q - p) * P.b - 3 * p * P.m - q * (6 * P.cb + 8 * P.db - 2 * P.rb) ≤ 0 by have := V.I4b_ind; omega)
  have h11 := mul_le_of_nonneg_left hs11 (show P.a + P.m - P.n ≤ 0 by have := V.S_am; omega)
  have h16 := mul_le_of_nonneg_left hw4 (show P.r - P.d ≤ 0 by have := V.S_rd; omega)
  have h17 := mul_le_of_nonneg_left hw4 (show P.h1 + P.k_old - P.h ≤ 0 by have := V.S_h1k; omega)
  have h20 := mul_le_of_nonneg_left hs20 (show P.c - P.cb ≤ 0 by have := V.S_ccb; omega)
  have h25 := mul_le_of_nonneg_left hs25 (show P.rb - P.db ≤ 0 by have := V.S_rbdb; omega)
  have h26 := mul_le_of_nonneg_left hs26 (show P.h1b - P.hb ≤ 0 by have := V.S_h1bhb; omega)
  have h27 := mul_le_of_nonneg_left hs27 (show P.h1b + P.db + P.mruinb - P.cb ≤ 0 by have := V.S_pig; omega)
  have hd_pos : 0 ≤ 216 * (7 * q - p) * P.d := Int.mul_nonneg hsd V.hd_nn
  have hid := thm19_parametric_farkas_algebraic_identity P p q
  simp only [Int.mul_zero] at h0 h2 h3 h4 h5 h8 h9 h11 h16 h17 h20 h25 h26 h27
  have h3x : 48 * (85 * q - 9 * p) * P.tau ≤ 108 * (105 * q - 11 * p) * P.n := by
    dsimp only at hid
    omega
  have eL : 48 * (85 * q - 9 * p) * P.tau = 3 * (16 * (85 * q - 9 * p) * P.tau) := by
    have h48 : (48 : Int) = 3 * 16 := rfl
    rw [h48, Int.mul_assoc 3 16, Int.mul_assoc 3]
  have eR : 108 * (105 * q - 11 * p) * P.n = 3 * (36 * (105 * q - 11 * p) * P.n) := by
    have h108 : (108 : Int) = 3 * 36 := rfl
    rw [h108, Int.mul_assoc 3 36, Int.mul_assoc 3]
  omega
