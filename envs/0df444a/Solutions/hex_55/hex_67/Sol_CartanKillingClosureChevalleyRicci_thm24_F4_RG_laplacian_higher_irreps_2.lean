-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm24_F4_RG_laplacian_higher_irreps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:11:45.845879+00:00
-- url     : https://prove2.me/submissions/19b33165-7c8c-4cc6-9251-5b5708cf12f3

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    -- 1.414 < sqrt(2) < 1.415 => 3 - 3*sqrt(2)/2 < 879/1000 < 2 < 3 < 4 < 3 + 3*sqrt(2)/2
    (1414 : Int) * 1414 < 2 * 1000 * 1000 ∧
    (1415 : Int) * 1415 > 2 * 1000 * 1000 ∧
    -- 2*b + (879/1000)*a < 4*b + 2*a < 5*b + 3*a < 6*b + 3*a
    (2000 * b + 879 * a < 4000 * b + 2000 * a) ∧
    (4000 * b + 2000 * a < 5000 * b + 3000 * a) ∧
    (5000 * b + 3000 * a < 6000 * b + 3000 * a) := by
  exact ⟨by decide, by decide, by omega, by omega, by omega⟩
