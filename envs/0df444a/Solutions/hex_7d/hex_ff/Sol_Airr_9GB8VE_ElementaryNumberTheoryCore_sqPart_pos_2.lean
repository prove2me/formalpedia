-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:01:59.533085+00:00
-- url     : https://prove2.me/submissions/446aa4fa-c9d4-4cbd-a865-4e769f0ba2e8

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
import Theorems.hex_0c.hex_72.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_one
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 1 ≤ n) : 1 ≤ sqPart n := by
  induction n using strongInd with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => rw [sqPart_one]; exact Nat.le_refl 1
    | m + 2 =>
      conv => rhs; unfold sqPart
      have hspec := minPrimeFactor_spec (m + 2) (by omega)
      let p := minPrimeFactor (m + 2)
      simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
      let q := (m + 2) / p
      have hq_pos : 1 ≤ q := by
        rcases hspec.2.1 with ⟨k, hk⟩
        have hqeq : q = k := by
          show (m + 2) / p = k
          rw [hk]; exact Nat.mul_div_right k (by have := hspec.1.1; omega)
        by_cases hk0 : k = 0
        · subst hk0; simp at hk
        · omega
      have hq_lt : q < m + 2 := Nat.div_lt_self (Nat.succ_pos _) hspec.1.1
      change 1 ≤ if p ∣ q then p * sqPart (q / p) else sqPart q
      split
      · rename_i hpq
        rcases hpq with ⟨r, hr⟩
        have hr_eq : q / p = r := by rw [hr]; exact Nat.mul_div_right r (by have := hspec.1.1; omega)
        have hr_pos : 1 ≤ q / p := by
          by_cases hr0 : r = 0
          · subst hr0; simp at hr; omega
          · omega
        have hqp_lt : q / p < m + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self q p) hq_lt
        have hih := ih (q / p) hqp_lt hr_pos
        have := Nat.mul_le_mul (show 1 ≤ p by have := hspec.1.1; omega) hih
        simpa using this
      · exact ih q hq_lt hq_pos
