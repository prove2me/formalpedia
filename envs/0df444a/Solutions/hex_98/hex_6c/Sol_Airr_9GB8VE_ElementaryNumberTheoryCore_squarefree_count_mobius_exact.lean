-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.squarefree_count_mobius_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:03:06.100815+00:00
-- url     : https://prove2.me/submissions/d407e932-472c-4dc1-833e-2d25c50913d2

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_41.hex_40.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_sq_indicator
import Theorems.hex_f2.hex_a9.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_nat_succ_div
import Theorems.hex_2e.hex_20.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_congr
import Theorems.hex_00.hex_74.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_extend_zero
import Theorems.hex_08.hex_c1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_swap

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (N : Nat) :
    (squarefreeCount N : Int) =
    sum1ToInt (fun d => mobius d * ((N / (d * d) : Nat) : Int)) (Nat.sqrt N) := by
  have hcast : (squarefreeCount N : Int) =
      sum1ToInt (fun n => if isSquarefreeBool n then (1 : Int) else 0) N := by
    unfold squarefreeCount sum1To sum1ToInt
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [sumRange, sumRangeInt, Int.natCast_add, ih]
      split <;> simp
  rw [hcast]
  have hsub : sum1ToInt (fun n => if isSquarefreeBool n then (1 : Int) else 0) N =
      sum1ToInt (fun n => sum1ToInt (fun d => if d * d ∣ n then mobius d else 0) N) N := by
    apply sum1ToInt_congr
    intro n hn1 hnN
    rw [← mobius_sq_indicator n hn1]
    symm
    exact sum1ToInt_extend_zero hnN (fun k hk _ => by
      have hnd : ¬(k * k ∣ n) := fun hd => by
        have h1 : k * k ≤ n := Nat.le_of_dvd (by omega) hd
        have h2 : k ≤ k * k := Nat.le_mul_self k
        omega
      simp [hnd])
  rw [hsub, sum1ToInt_swap]
  have hinner : ∀ d, 1 ≤ d → d ≤ N →
      sum1ToInt (fun n => if d * d ∣ n then mobius d else 0) N =
      mobius d * ((N / (d * d) : Nat) : Int) := by
    intro d hd _
    have hdd_pos : 0 < d * d := Nat.mul_pos (by omega) (by omega)
    have hcount : ∀ M, sum1ToInt (fun n => if d * d ∣ n then mobius d else 0) M =
        mobius d * ((M / (d * d) : Nat) : Int) := by
      intro M
      induction M with
      | zero => simp [sum1ToInt, sumRangeInt]
      | succ M ihM =>
        unfold sum1ToInt at ihM ⊢
        simp only [sumRangeInt, ihM]
        rw [nat_succ_div M (d * d) hdd_pos]
        split
        · simp only [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        · simp
    exact hcount N
  have hcongr : sum1ToInt (fun d => sum1ToInt (fun n => if d * d ∣ n then mobius d else 0) N) N =
      sum1ToInt (fun d => mobius d * ((N / (d * d) : Nat) : Int)) N := by
    apply sum1ToInt_congr
    intro d hd1 hdN
    exact hinner d hd1 hdN
  rw [hcongr]
  have hu_le : Nat.sqrt N ≤ N := by
    cases hu : Nat.sqrt N with
    | zero => exact Nat.zero_le N
    | succ u' =>
      have h1 : (u' + 1) * (u' + 1) ≤ N := hu ▸ Nat.sqrt_le N
      have h2 : u' + 1 ≤ (u' + 1) * (u' + 1) := Nat.le_mul_self (u' + 1)
      omega
  exact sum1ToInt_extend_zero hu_le (fun k hk _ => by
    have hlt : N < k * k := by
      have h1 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have h2 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.lt_of_lt_of_le h1 h2
    rw [Nat.div_eq_of_lt hlt]
    simp)
