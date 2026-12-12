-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_eq_one_iff_isSquarefree
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:02:32.728919+00:00
-- url     : https://prove2.me/submissions/a2f63927-28d6-4a37-82b4-c743e6d8c4ba

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
import Theorems.hex_6c.hex_b1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_one
import Theorems.hex_0c.hex_72.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_one
import Theorems.hex_7d.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_pos
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 1 ≤ n) :
    sqPart n = 1 ↔ isSquarefreeBool n = true := by
  induction n using strongInd with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => simp [sqPart_one, isSquarefreeBool, mobius_one]
    | m + 2 =>
      have hspec := minPrimeFactor_spec (m + 2) (by omega)
      let p := minPrimeFactor (m + 2)
      have hp : IsPrime p := hspec.1
      let q := (m + 2) / p
      have hm_eq : m + 2 = p * q := (Nat.mul_div_cancel' hspec.2.1).symm
      have hq_pos : 1 ≤ q := by
        have hne : q ≠ 0 := by intro hq0; rw [hq0, Nat.mul_zero] at hm_eq; omega
        exact Nat.pos_of_ne_zero hne
      have hq_lt : q < m + 2 := Nat.div_lt_self (Nat.succ_pos _) hp.1
      have hsq_unf : sqPart (m + 2) = if p ∣ q then p * sqPart (q / p) else sqPart q := by
        conv => lhs; unfold sqPart
        simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
        rfl
      have hmob_unf : mobius (m + 2) = if p ∣ q then 0 else -(mobius q) := by
        conv => lhs; unfold mobius
        simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
        rfl
      unfold isSquarefreeBool
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, bne_iff_ne, ne_eq, hsq_unf, hmob_unf]
      by_cases hpq : p ∣ q
      · simp only [hpq, ↓reduceIte]
        have hr_pos : 1 ≤ q / p := by
          rcases hpq with ⟨r, hr⟩
          have hr_eq : q / p = r := by rw [hr]; exact Nat.mul_div_right r (by have := hp.1; omega)
          by_cases hr0 : r = 0
          · subst hr0; simp at hr; omega
          · omega
        have hsp_pos := sqPart_pos (q / p) hr_pos
        have hgt1 : 2 ≤ p * sqPart (q / p) := by
          have := hp.1
          have := Nat.mul_le_mul_left p hsp_pos
          omega
        constructor
        · intro h; omega
        · intro h; exact False.elim (h trivial)
      · simp only [hpq, ↓reduceIte]
        have hih := ih q hq_lt hq_pos
        unfold isSquarefreeBool at hih
        have hq_ne0 : q ≠ 0 := by omega
        simp only [hq_ne0, beq_iff_eq, ↓reduceIte, bne_iff_ne, ne_eq] at hih
        rw [hih]
        constructor
        · intro h hneg; exact h (by omega)
        · intro h h0; exact h (by rw [h0]; rfl)
