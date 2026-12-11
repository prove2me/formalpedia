-- Prove2me | solution 1 for SpecialFunctionMonotonicity.polygamma_turan_spread_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:01:19.997717+00:00
-- url     : https://prove2.me/submissions/1cef5251-6ccd-4418-a541-57cd9b42fd91

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_be.hex_d0.Thm_SpecialFunctionMonotonicity_fact_pos_eq

open SpecialFunctionMonotonicity

theorem solution (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (fact (m + k)) ^ 2 * fact (m - 1) * fact (m + 2 * k - 1) * (m * (m + 2 * k))
      = (fact (m + k - 1)) ^ 2 * fact m * fact (m + 2 * k) * (m + k) ^ 2 ∧
    m * (m + 2 * k) + k ^ 2 = (m + k) ^ 2 ∧
    m * (m + 2 * k) < (m + k) ^ 2 := by
  have hfm : fact m = m * fact (m - 1) := fact_pos_eq m hm
  have hfmk : fact (m + k) = (m + k) * fact (m + k - 1) := fact_pos_eq (m + k) (by omega)
  have hfm2k : fact (m + 2 * k) = (m + 2 * k) * fact (m + 2 * k - 1) :=
    fact_pos_eq (m + 2 * k) (by omega)
  have h1 :
      (fact (m + k)) ^ 2 * fact (m - 1) * fact (m + 2 * k - 1) * (m * (m + 2 * k))
        = (fact (m + k - 1)) ^ 2 * fact m * fact (m + 2 * k) * (m + k) ^ 2 := by
    rw [hfm, hfmk, hfm2k]; grind
  have h2 : m * (m + 2 * k) + k ^ 2 = (m + k) ^ 2 := by grind
  have h3 : 0 < k ^ 2 := by
    have : k ^ 2 = k * k := by grind
    rw [this]; exact Nat.mul_pos (by omega) (by omega)
  exact ⟨h1, h2, by omega⟩
