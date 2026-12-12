-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm12_Cn_weighted_specializations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:16:44.172514+00:00
-- url     : https://prove2.me/submissions/f9963926-5f99-4973-bd82-0bc2a7b3f04a

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3
theorem solution (n : Int) (hn : 2 ≤ n) :
    (n ^ 3 * 1 + n * 1 ^ 3 - 2 * n * 1 - 4 * n - 2 * 1 ^ 2 + 6 = (n - 1) * (n ^ 2 + n - 4)) ∧
    (n ^ 3 * 2 + n * 2 ^ 3 - 2 * n * 2 - 4 * n - 2 * 2 ^ 2 + 6 = 2 * (n - 1) * (n ^ 2 + n + 1)) ∧
    (n ^ 3 * 4 + n * 4 ^ 3 - 2 * n * 4 - 4 * n - 2 * 4 ^ 2 + 6 = 2 * (2 * n ^ 3 + 26 * n - 13)) ∧
    (2 * (n - 1) * (n ^ 2 + n + 1) * (n + 1) > (n ^ 2 + n - 4) * (n ^ 2 + 2)) ∧
    ((2 * n ^ 3 + 26 * n - 13) * (n ^ 2 + 2) > (n - 1) * (n ^ 2 + n + 1) * (n ^ 2 + 14)) := by
  refine ⟨(by ring), (by ring), (by ring), ?_, ?_⟩
  · nlinarith [sq_nonneg n, mul_nonneg (by linarith : (0:Int) ≤ n - 2) (sq_nonneg n), mul_nonneg (by linarith : (0:Int) ≤ n - 2) (by linarith : (0:Int) ≤ n)]
  · nlinarith [sq_nonneg n, mul_nonneg (by linarith : (0:Int) ≤ n - 2) (sq_nonneg n), mul_nonneg (by linarith : (0:Int) ≤ n - 2) (by linarith : (0:Int) ≤ n), sq_nonneg (n^2)]
