-- Prove2me | solution 1 for HeisenbergSU3Chasms.kd_two_state_ando_bochner_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:06:53.568711+00:00
-- url     : https://prove2.me/submissions/a34cbcb4-dd99-42d7-ac94-3fbc93ed0fad

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left
import Theorems.hex_85.hex_19.Thm_HeisenbergSU3Chasms_sumN_nonneg
import Theorems.hex_59.hex_3b.Thm_HeisenbergSU3Chasms_sumN_reverse
import Theorems.hex_81.hex_a1.Thm_HeisenbergSU3Chasms_sumN_sub

open HeisenbergSU3Chasms

theorem solution (m : Nat) (N R : Nat → Rat)
    (hR : ∀ b, b < m → 0 ≤ R b) :
    let d : Rat := (m : Rat) + 1
    let A : Rat := sumN m N / 2
    let swapSum : Rat := sumN m (fun b => N (m - 1 - b) - N b)
    let interSum : Rat := sumN m (fun b => R b - (d - 2) * N b)
    let B_lower : Rat := (swapSum + interSum) / 4 + d * A
    swapSum = 0 ∧
    B_lower - ((d + 2) / 2) * A = sumN m R / 4 ∧
    0 ≤ B_lower - ((d + 2) / 2) * A := by
  intro d A swapSum interSum B_lower
  have hswap : swapSum = 0 := by
    dsimp only [swapSum]
    rw [sumN_sub, sumN_reverse m N]
    grind
  have hinter : interSum = sumN m R - (d - 2) * sumN m N := by
    dsimp only [interSum]
    rw [sumN_sub, sumN_mul_left]
  have hRnonneg : 0 ≤ sumN m R := sumN_nonneg m R hR
  refine ⟨hswap, ?_, ?_⟩
  · dsimp only [B_lower, A]
    rw [hswap, hinter]
    grind
  · dsimp only [B_lower, A]
    rw [hswap, hinter]
    grind
