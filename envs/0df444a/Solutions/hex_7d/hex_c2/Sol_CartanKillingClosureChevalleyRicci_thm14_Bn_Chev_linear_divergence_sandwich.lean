-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm14_Bn_Chev_linear_divergence_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:18:36.706773+00:00
-- url     : https://prove2.me/submissions/cdc84188-9db8-42bb-8fea-2068f17a16af

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3
theorem solution (n : Int) (hn : 4 ≤ n) :
    let m := n - 4
    let den := 2720 * n * (17 * n ^ 2 - 32 * n + 14)
    let tr_num := 10 * (4624 * n ^ 4 - 12223 * n ^ 3 + 10432 * n ^ 2 - 1858 * n - 1560)
    let det_num := -(92480 * n ^ 5 - 568412 * n ^ 4
        + 1227826 * n ^ 3 - 1088424 * n ^ 2 + 303874 * n + 34287)
    let p_upper := den * (n - 3) ^ 2 + tr_num * (n - 3) + det_num
    let p_lower := den * (2 * n - 5) ^ 2 + 2 * tr_num * (2 * n - 5) + 4 * det_num
    p_upper < 0 ∧ 0 < p_lower ∧
    -p_upper = (((57018 * m + 692624) * m + 3092716) * m + 6013398) * m + 4288951 ∧
    p_lower = 4 * ((((12342 * m + 141821) * m + 591664) * m + 1050432) * m + 656809) := by
  intro m den tr_num det_num p_upper p_lower
  obtain ⟨k, rfl⟩ : ∃ k : Int, n = k + 4 := ⟨n - 4, by ring⟩
  have hk : 0 ≤ k := by linarith
  have hm : m = k := by show k + 4 - 4 = k; ring
  have h1 : -p_upper = (((57018 * m + 692624) * m + 3092716) * m + 6013398) * m + 4288951 := by
    simp only [p_upper, den, tr_num, det_num, hm]; ring
  have h2 : p_lower = 4 * ((((12342 * m + 141821) * m + 591664) * m + 1050432) * m + 656809) := by
    simp only [p_lower, den, tr_num, det_num, hm]; ring
  refine ⟨?_, ?_, h1, h2⟩
  · have : 0 < (((57018 * m + 692624) * m + 3092716) * m + 6013398) * m + 4288951 := by rw [hm]; positivity
    linarith
  · rw [h2, hm]; positivity
