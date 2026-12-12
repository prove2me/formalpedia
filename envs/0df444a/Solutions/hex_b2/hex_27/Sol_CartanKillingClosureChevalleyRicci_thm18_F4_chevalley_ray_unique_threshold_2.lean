-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm18_F4_chevalley_ray_unique_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:10:21.593165+00:00
-- url     : https://prove2.me/submissions/42be7523-cf8c-47fe-9c1c-1d7282ff8fb8

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_f5.hex_f1.Thm_CartanKillingClosureChevalleyRicci_pow_nonneg_int
import Theorems.hex_10.hex_33.Thm_CartanKillingClosureChevalleyRicci_pow_pos_int

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    -- Cleared second derivative b^2 * P''_{F_4}(a/b) > 0 for all a >= 0, b > 0:
    let ddp := 34000560 * (a ^ 2) + 14951790 * (a * b) + 1700550 * (b ^ 2)
    0 < ddp ∧
    (let q (u v : Int) := 2833380 * u ^ 4 + 2491965 * u ^ 3 * v + 850275 * u ^ 2 * v ^ 2
        - 496452 * u * v ^ 3 - 827072 * v ^ 4
     q 0 1 < 0 ∧ q 584205 1000000 < 0 ∧ q 584206 1000000 > 0 ∧ q 1 1 > 0) ∧
    (let ql (u v : Int) := 34980 * u ^ 4 - 47625 * u ^ 3 * v + 27470 * u ^ 2 * v ^ 2
        - 217469 * u * v ^ 3 - 624428 * v ^ 4
     ql 2752616 1000000 < 0 ∧ ql 2752617 1000000 > 0) := by
  intro ddp
  have ha2 : 0 ≤ a ^ 2 := pow_nonneg_int ha 2
  have hb2 : 0 < b ^ 2 := pow_pos_int hb 2
  have h11 : 0 ≤ a * b := Int.mul_nonneg ha (Int.le_of_lt hb)
  exact ⟨by omega, by decide, by decide⟩
