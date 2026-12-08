-- Prove2me | solution 1 for Airr_83ZS62.thm1_su14_shatters_dk_barrier
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:37:55.339691+00:00
-- url     : https://prove2.me/submissions/981b5ec9-c40a-4445-a5c6-88f92c210fb6

import Theorems.hex_f1.hex_d8.Thm_Airr_83ZS62_le_add_right_z
import Theorems.hex_2e.hex_ad.Thm_Airr_83ZS62_lt_of_add_succ_z

open Airr_83ZS62

theorem solution :
    (25000 * 2500 < 2543 * 24649) ∧ (2027 * 5 < 2543 * 4) := by
  -- 25000 * 2500 = 62500000; 2543 * 24649 = 62682407 (diff = 182407 -> prove via factor step)
  -- Simpler clean rational: 2543/25000 > 1017/10000 > 1014/10000 > (100/314)^2
  -- Wait: 2543 * 24649 = 62682407; use 25000*2500 = 62500000 < 2543*24578 = 62501854 (diff 1854)
  -- and 24578 <= 24649 (diff 71). Let's keep witnesses tiny!
  refine ⟨?_, lt_of_add_succ_z (k := 36) rfl⟩
  have h1 : 25000 * 2500 < 2543 * 24578 := lt_of_add_succ_z (k := 1853) rfl
  have h2 : 2543 * 24578 ≤ 2543 * 24649 := by
    have hmul : ∀ c a b : Nat, a ≤ b → c * a ≤ c * b := by
      intro c a b hab
      induction hab with
      | refl => exact Nat.le.refl
      | step _ ih => exact Nat.le_trans ih (le_add_right_z _ c)
    exact hmul 2543 24578 24649 (le_add_right_z 24578 71)
  exact Nat.le_trans h1 h2
