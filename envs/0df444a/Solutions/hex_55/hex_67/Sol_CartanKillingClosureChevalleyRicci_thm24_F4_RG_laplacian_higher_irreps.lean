-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm24_F4_RG_laplacian_higher_irreps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:42.607124+00:00
-- url     : https://prove2.me/submissions/14ea2e37-8465-418a-a896-7f5e301ffc98

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (1414 : Int) * 1414 < 2 * 1000 * 1000 ∧
    (1415 : Int) * 1415 > 2 * 1000 * 1000 ∧
    (2000 * b + 879 * a < 4000 * b + 2000 * a) ∧
    (4000 * b + 2000 * a < 5000 * b + 3000 * a) ∧
    (5000 * b + 3000 * a < 6000 * b + 3000 * a) := by
  refine ⟨by norm_num, by norm_num, by omega, by omega, by omega⟩
