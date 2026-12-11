-- Prove2me | solution 1 for SpecialFunctionMonotonicity.polygamma_k1_alzer_wells_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:01:36.680384+00:00
-- url     : https://prove2.me/submissions/4bb6d377-49f6-47f4-9ff1-4f66b67ce4f6

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_be.hex_d0.Thm_SpecialFunctionMonotonicity_fact_pos_eq

open SpecialFunctionMonotonicity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (fact m) ^ 2 * (m + 1) = m * (fact (m - 1) * fact (m + 1)) ∧
    (fact (m + 1)) ^ 2 * (m + 2) = (m + 1) * (fact m * fact (m + 2)) ∧
    m * (m + 2) + 1 = (m + 1) ^ 2 := by
  have h1 : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have h2 : fact (m + 1) = (m + 1) * fact m := rfl
  have h3 : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
  refine ⟨?_, ?_, by grind⟩
  · rw [h2, h1]; grind
  · rw [h3]; grind
