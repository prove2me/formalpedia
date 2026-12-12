-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.balanced_walsh_parity_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:37:07.61546+00:00
-- url     : https://prove2.me/submissions/0a1b56e7-27fb-499b-a068-4f735d658a63

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_fd.hex_4e.Thm_HypercubeBirkhoffGapV3_popcount_shift_top
import Theorems.hex_a3.hex_3d.Thm_HypercubeBirkhoffGapV3_sumFin_add
import Theorems.hex_5f.hex_58.Thm_HypercubeBirkhoffGapV3_sumFin_split_pow2

open HypercubeBirkhoffGapV3

theorem solution (L : Nat) :
    sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) ∧
    sumFin (fun S => if popcount S (L + 1) % 2 = 1 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) := by
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
  have hpair : ∀ m, m ≤ 2 ^ L →
      sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) m +
      sumFin (fun S => if popcount (S + 2 ^ L) (L + 1) % 2 = 0 then 1 else 0) m = (m : Int) := by
    intro m hm
    induction m with
    | zero => simp [sumFin]
    | succ m ih =>
      simp only [sumFin]
      have ⟨h1, h2⟩ := popcount_shift_top m L (by omega)
      rw [h1, h2]
      have hih := ih (by omega)
      by_cases hp : popcount m L % 2 = 0
      · have hp1 : ¬ ((popcount m L + 1) % 2 = 0) := by omega
        simp only [hp, hp1, ↓reduceIte]; omega
      · have hp1 : (popcount m L + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]; omega
  have heven : sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) := by
    rw [hpow, sumFin_split_pow2]
    have := hpair (2 ^ L) (Nat.le_refl _)
    simpa using this
  have htotal : sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) +
      sumFin (fun S => if popcount S (L + 1) % 2 = 1 then 1 else 0) (2 ^ (L + 1)) = (2 ^ (L + 1) : Int) := by
    rw [← sumFin_add]
    have h1 : ∀ m, sumFin (fun S => (if popcount S (L + 1) % 2 = 0 then (1 : Int) else 0) +
        (if popcount S (L + 1) % 2 = 1 then 1 else 0)) m = (m : Int) := by
      intro m
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        simp only [sumFin, ih]
        split <;> split <;> omega
    simpa using h1 (2 ^ (L + 1))
  have h2pow : ((2 ^ (L + 1) : Nat) : Int) = 2 * ((2 ^ L : Nat) : Int) := by
    rw [Nat.pow_succ]; push_cast; omega
  exact ⟨heven, by omega⟩
