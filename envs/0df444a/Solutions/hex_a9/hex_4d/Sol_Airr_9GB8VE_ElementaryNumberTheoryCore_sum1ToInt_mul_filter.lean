-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_mul_filter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:00:30.575836+00:00
-- url     : https://prove2.me/submissions/319752b3-3a27-4097-b046-e8576d0794e0

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_37.hex_4d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_split
import Theorems.hex_91.hex_ac.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_congr
import Theorems.hex_64.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_zero

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (p : Nat) (hp : 1 ≤ p) (f : Nat → Int) (M : Nat) :
    sum1ToInt (fun d => if p ∣ d then f d else 0) (p * M) =
    sum1ToInt (fun k => f (p * k)) M := by
  induction M with
  | zero => simp [sum1ToInt, sumRangeInt]
  | succ M ih =>
    have heq : p * (M + 1) = p * M + p := Nat.mul_succ p M
    rw [heq, sum1ToInt_split, ih]
    unfold sum1ToInt at ih ⊢
    simp only [sumRangeInt]
    have hblock : sumRangeInt (fun k => if p ∣ (p * M + k + 1) then f (p * M + k + 1) else 0) p =
        f (p * (M + 1)) := by
      have hp1 : (p - 1) + 1 = p := by omega
      have hsr : sumRangeInt (fun k => if p ∣ (p * M + k + 1) then f (p * M + k + 1) else 0) p =
          sumRangeInt (fun k => if p ∣ (p * M + k + 1) then f (p * M + k + 1) else 0) (p - 1) +
          (if p ∣ (p * M + (p - 1) + 1) then f (p * M + (p - 1) + 1) else 0) := by
        conv => lhs; arg 2; rw [← hp1]
        rfl
      rw [hsr]
      have hlast : p * M + (p - 1) + 1 = p * (M + 1) := by rw [Nat.mul_succ]; omega
      rw [hlast]
      simp only [Nat.dvd_mul_right p (M + 1), ↓reduceIte]
      have hpre : sumRangeInt (fun k => if p ∣ (p * M + k + 1) then f (p * M + k + 1) else 0) (p - 1) = 0 := by
        have hcongr : sumRangeInt (fun k => if p ∣ (p * M + k + 1) then f (p * M + k + 1) else 0) (p - 1) =
            sumRangeInt (fun _ => 0) (p - 1) := by
          apply sumRangeInt_congr
          intro k hk
          have hnd : ¬(p ∣ (p * M + k + 1)) := by
            intro hd
            have hadd : p * M + k + 1 = p * M + (k + 1) := by omega
            rw [hadd] at hd
            have h1 : p ∣ (k + 1) := (Nat.dvd_add_right (Nat.dvd_mul_right p M)).mp hd
            have := Nat.le_of_dvd (Nat.succ_pos k) h1
            omega
          simp [hnd]
        rw [hcongr, sumRangeInt_zero]
      rw [hpre, Int.zero_add]
    rw [hblock]
