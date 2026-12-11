-- Prove2me | solution 1 for SpecialFunctionMonotonicity.polygamma_k2_collapse_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:01:53.473432+00:00
-- url     : https://prove2.me/submissions/de3825ba-d02d-489c-8dfb-3f1f6fb01710

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_be.hex_d0.Thm_SpecialFunctionMonotonicity_fact_pos_eq

open SpecialFunctionMonotonicity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (fact (m + 1)) ^ 2 * ((m + 2) * (m + 3))
      = (m * (m + 1)) * (fact (m - 1) * fact (m + 3)) ∧
    (fact (m + 2)) ^ 2 * ((m + 3) * (m + 4))
      = ((m + 1) * (m + 2)) * (fact m * fact (m + 4)) ∧
    m * (m + 1) * (m + 4) < (m + 1) * (m + 2) * (m + 2) := by
  have hf0 : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have hf1 : fact (m + 1) = (m + 1) * fact m := rfl
  have hf2 : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
  have hf3 : fact (m + 3) = (m + 3) * fact (m + 2) := rfl
  have hf4 : fact (m + 4) = (m + 4) * fact (m + 3) := rfl
  have heq1 :
      (fact (m + 1)) ^ 2 * ((m + 2) * (m + 3))
        = (m * (m + 1)) * (fact (m - 1) * fact (m + 3)) := by
    rw [hf3, hf2, hf1, hf0]; grind
  have heq2 :
      (fact (m + 2)) ^ 2 * ((m + 3) * (m + 4))
        = ((m + 1) * (m + 2)) * (fact m * fact (m + 4)) := by
    rw [hf4, hf3, hf2, hf1]; grind
  have hdiff : m * (m + 1) * (m + 4) + 4 * (m + 1) = (m + 1) * (m + 2) * (m + 2) := by grind
  exact ⟨heq1, heq2, by omega⟩
