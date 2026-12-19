-- Prove2me | solution 1 for ChoresWMMS.ELB.cost_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:54:33.273122+00:00
-- url     : https://prove2.me/submissions/53a6c1de-d09b-4c78-bcc5-965a70ff3da9

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open ChoresWMMS ChoresWMMS.ELB

theorem solution (t K : ℕ) (x h : Node K) :
    ((h.1 : ℕ) ≤ (x.1 : ℕ) → (inst t K).v x h = 1 / 2 ^ (x.1 : ℕ)) ∧
    ((x.1 : ℕ) < (h.1 : ℕ) → (inst t K).v x h = 1 / 2 ^ (h.1 : ℕ)) ∧
    ((x.1 : ℕ) = 0 → (inst t K).v x h = 1 / 2 ^ (h.1 : ℕ)) ∧
    (inst t K).v x h ≤ 1 / 2 ^ (x.1 : ℕ) := by
  show (_ → cost x h = _) ∧ (_ → cost x h = _) ∧ (_ → cost x h = _) ∧ cost x h ≤ _
  unfold cost
  refine ⟨fun hb => by rw [max_eq_left hb], fun hb => by rw [max_eq_right hb.le],
    fun h0 => by rw [h0, max_eq_right (Nat.zero_le _)], ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
