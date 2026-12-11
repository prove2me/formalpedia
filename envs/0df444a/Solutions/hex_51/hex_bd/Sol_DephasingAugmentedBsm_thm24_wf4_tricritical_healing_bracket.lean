-- Prove2me | solution 1 for DephasingAugmentedBsm.thm24_wf4_tricritical_healing_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:10:19.232333+00:00
-- url     : https://prove2.me/submissions/449f63d0-67d8-4b67-90b2-0144b854b308

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution :
    -- With al = 12 = 36/3, be = 25/3 (denom 3):
    -- rho = 2 + 6*12*(25/3) = 602, d_S = 4 + 6*(25/3) = 54.
    -- psi_S(g) + 47*phi_S(g) = 48*602 + 48*2*54*g + 50*g^2 = 28896 + 5184*g + 50*g^2.
    -- Evaluate 3^7 * (4*(al*be+1)) * det_num:
    -- Let C_cl = 3^7 * wf4TrivClDetNum(12, 25/3) = 3^2 * wf4TrivClDetHom(36, 25, 3)
    -- and C_th = 3^7 * wf4TrivThCoeff(12, 25/3) (homogenized degree 7!).
    let C_cl : Int := 9 * wf4TrivClDetHom 36 25 3
    let C_th : Int :=
      144 * 36 ^ 4 * 25 ^ 3 + 144 * 36 ^ 3 * 25 ^ 3 * 3 + 564 * 36 ^ 3 * 25 ^ 2 * 3 ^ 2
      + 144 * 36 ^ 2 * 25 ^ 2 * 3 ^ 3 + 428 * 36 ^ 2 * 25 * 3 ^ 4 + 24 * 36 * 25 ^ 2 * 3 ^ 4
      + 72 * 36 * 3 ^ 6 + 24 * 25 * 3 ^ 6
    let denom_val (gN D : Int) : Int := 28896 * D ^ 2 + 5184 * gN * D + 50 * gN ^ 2
    denom_val 7069 10000 * C_cl - 47 * 10000 ^ 2 * C_th < 0 ∧
    0 < denom_val 7070 10000 * C_cl - 47 * 10000 ^ 2 * C_th := by
  constructor <;> decide
