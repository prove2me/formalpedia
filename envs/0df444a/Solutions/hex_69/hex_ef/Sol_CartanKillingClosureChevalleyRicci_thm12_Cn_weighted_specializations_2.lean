-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm12_Cn_weighted_specializations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:08:47.0379+00:00
-- url     : https://prove2.me/submissions/032975ba-bb8d-4293-846f-a7a88e509f5b

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 2 ≤ n) :
    (n ^ 3 * 1 + n * 1 ^ 3 - 2 * n * 1 - 4 * n - 2 * 1 ^ 2 + 6 = (n - 1) * (n ^ 2 + n - 4)) ∧
    (n ^ 3 * 2 + n * 2 ^ 3 - 2 * n * 2 - 4 * n - 2 * 2 ^ 2 + 6 = 2 * (n - 1) * (n ^ 2 + n + 1)) ∧
    (n ^ 3 * 4 + n * 4 ^ 3 - 2 * n * 4 - 4 * n - 2 * 4 ^ 2 + 6 = 2 * (2 * n ^ 3 + 26 * n - 13)) ∧
    (2 * (n - 1) * (n ^ 2 + n + 1) * (n + 1) > (n ^ 2 + n - 4) * (n ^ 2 + 2)) ∧
    ((2 * n ^ 3 + 26 * n - 13) * (n ^ 2 + 2) > (n - 1) * (n ^ 2 + n + 1) * (n ^ 2 + 14)) := by
  let a := n - 2
  have ha : 0 ≤ a := by omega
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · have hd1 : 2 * (n - 1) * (n ^ 2 + n + 1) * (n + 1) - (n ^ 2 + n - 4) * (n ^ 2 + 2) =
        (((a + 9) * a + 32) * a + 48) * a + 30 := by grind
    have hp : 0 < (((a + 9) * a + 32) * a + 48) * a + 30 :=
      horner_pos ha (horner_pos ha (horner_pos ha (show 0 < a + 9 by omega) (by decide)) (by decide)) (by decide)
    omega
  · have hd2 : (2 * n ^ 3 + 26 * n - 13) * (n ^ 2 + 2)
        - (n - 1) * (n ^ 2 + n + 1) * (n ^ 2 + 14) =
        ((((a + 10) * a + 56) * a + 164) * a + 276) * a + 204 := by grind
    have hp : 0 < ((((a + 10) * a + 56) * a + 164) * a + 276) * a + 204 :=
      horner_pos ha (horner_pos ha (horner_pos ha (horner_pos ha (show 0 < a + 10 by omega) (by decide)) (by decide)) (by decide)) (by decide)
    omega
