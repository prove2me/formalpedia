-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm14_Bn_Chev_linear_divergence_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:09:20.187784+00:00
-- url     : https://prove2.me/submissions/6a1b7a91-a2e4-47b5-bf85-c6be19cfef05

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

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
  have hm : 0 ≤ m := by omega
  have eu : -p_upper = (((57018 * m + 692624) * m + 3092716) * m + 6013398) * m + 4288951 := by grind
  have el : p_lower = 4 * ((((12342 * m + 141821) * m + 591664) * m + 1050432) * m + 656809) := by grind
  have h1 : 0 < -p_upper := by
    rw [eu]
    exact horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)
  have h2 : 0 < (((12342 * m + 141821) * m + 591664) * m + 1050432) * m + 656809 :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)
  exact ⟨by omega, by omega, eu, el⟩
