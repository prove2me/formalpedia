-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm20_chevalley_sign_dichotomy_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:29:37.054624+00:00
-- url     : https://prove2.me/submissions/9b16b100-5814-4818-8ecd-72470c11b176

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (nC nB : Int) (hC : 2 ≤ nC) (hB : 3 ≤ nB) :
    (0 < 2 * nC ^ 3 + 26 * nC - 13) ∧
    (mat_Bn_Chev_QStriv nB).det < 0 ∧
    ((156240 : Int) * (-999) * (-999) - 1057791 * (-999) * 1000 - 1213024 * 1000 * 1000 < 0) ∧
    ((29635200 : Int) * (-3749) * (-3749) * (-3749) - 323969352 * (-3749) * (-3749) * 1000
        - 456829534 * (-3749) * 1000 * 1000 + 4403653469 * 1000 * 1000 * 1000 > 0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · nlinarith [pow_pos (show (0:Int) < nC by omega) 3]
  · obtain ⟨k, rfl⟩ : ∃ k, nB = k + 3 := ⟨nB - 3, by ring⟩
    have hk : 0 ≤ k := by omega
    simp only [Mat2.det, mat_Bn_Chev_QStriv]
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5, pow_nonneg hk 6, pow_nonneg hk 7, pow_nonneg hk 8]
