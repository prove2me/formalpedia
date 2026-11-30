-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.fn_stored
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:33.357077+00:00
-- url     : https://prove2.me/submissions/e8c3895a-1464-4e63-9ff6-236ccf983b8d

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.PR

namespace RS3_PR9a

theorem len_eq (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) :
    (storedList N T D f dr).length = if rainbowRegime (params N T D f) then
      6 + (params N T D f).ell * (2 * (params N T D f).t) +
        (params N T D f).ell * (2 * (params N T D f).m) else 6 + N := by
  by_cases h : rainbowRegime (params N T D f)
  · simp only [storedList, if_pos h]
    simp [List.length_flatMap, tablePairs]
    ring
  · simp only [storedList, if_neg h]
    simp; omega

end RS3_PR9a

theorem solution (N T D : ℕ) (f : ℕ → ℕ) (dr dr' : ℕ → ℕ) :
    6 ≤ (storedList N T D f dr).length ∧
    (storedList N T D f dr).getD 0 0 = (if rainbowRegime (params N T D f) then 1 else 0) ∧
    (storedList N T D f dr).getD 1 0 = N ∧
    (storedList N T D f dr).getD 2 0 = (params N T D f).P ∧
    (storedList N T D f dr).getD 3 0 = (params N T D f).ell ∧
    (storedList N T D f dr).getD 4 0 = (params N T D f).m ∧
    (storedList N T D f dr).getD 5 0 = (params N T D f).t ∧
    numCoins (params N T D f) ≤ (storedList N T D f dr).length ∧
    (storedList N T D f dr).length = (storedList N T D f dr').length := by
  rw [RS3_PR9a.len_eq N T D f dr, RS3_PR9a.len_eq N T D f dr']
  refine ⟨by split_ifs <;> omega, ?_⟩
  unfold numCoins blockLen
  by_cases h : rainbowRegime (params N T D f)
  · simp only [storedList, if_pos h, List.getD_eq_getElem?_getD]
    simp
    nlinarith
  · simp only [storedList, if_neg h, List.getD_eq_getElem?_getD]
    simp
