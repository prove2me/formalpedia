-- Prove2me | solution 1 for IntegralResistanceCore.three_mul_sumConsecProd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:23.420973+00:00
-- url     : https://prove2.me/submissions/5e7bf865-dec4-4c0c-8165-99713bdaaf4b

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (m : Nat) :
    3 * sumConsecProd m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumConsecProd]
    grind
