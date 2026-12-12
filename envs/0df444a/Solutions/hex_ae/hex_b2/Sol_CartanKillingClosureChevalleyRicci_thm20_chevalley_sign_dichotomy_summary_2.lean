-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm20_chevalley_sign_dichotomy_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:10:49.471142+00:00
-- url     : https://prove2.me/submissions/bf15f18a-2c1c-4862-a8d8-26084e24e02e

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos
import Theorems.hex_33.hex_4d.Thm_CartanKillingClosureChevalleyRicci_thm13_Bn_Chev_matrix_neg_det

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (nC nB : Int) (hC : 2 ≤ nC) (hB : 3 ≤ nB) :
    (0 < 2 * nC ^ 3 + 26 * nC - 13) ∧
    (mat_Bn_Chev_QStriv nB).det < 0 ∧
    ((156240 : Int) * (-999) * (-999) - 1057791 * (-999) * 1000 - 1213024 * 1000 * 1000 < 0) ∧
    ((29635200 : Int) * (-3749) * (-3749) * (-3749) - 323969352 * (-3749) * (-3749) * 1000
        - 456829534 * (-3749) * 1000 * 1000 + 4403653469 * 1000 * 1000 * 1000 > 0) := by
  have h1 : 0 < 2 * nC ^ 3 + 26 * nC - 13 := by
    have ha : 0 ≤ nC - 2 := by omega
    have heq : 2 * nC ^ 3 + 26 * nC - 13 = ((2 * (nC - 2) + 12) * (nC - 2) + 50) * (nC - 2) + 55 := by grind
    rw [heq]
    exact horner_pos ha (horner_pos ha (horner_pos ha (by decide) (by decide)) (by decide)) (by decide)
  have h2 := (thm13_Bn_Chev_matrix_neg_det nB hB).2.2.2
  exact ⟨h1, h2, by decide, by decide⟩
