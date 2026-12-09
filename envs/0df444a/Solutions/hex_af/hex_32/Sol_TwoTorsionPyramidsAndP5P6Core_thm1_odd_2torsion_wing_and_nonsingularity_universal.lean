-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.thm1_odd_2torsion_wing_and_nonsingularity_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:55:51.183012+00:00
-- url     : https://prove2.me/submissions/64b9159b-26b7-4d66-a743-2a822dec08bf

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9
import Theorems.hex_c2.hex_47.Thm_TwoTorsionPyramidsAndP5P6Core_linear_minus_rem_ne_zero
import Theorems.hex_13.hex_4c.Thm_TwoTorsionPyramidsAndP5P6Core_linear_plus_rem_ne_zero

open TwoTorsionPyramidsAndP5P6Core

theorem solution
    (q g : Nat) (c : Int) (hg_dvd : g ∣ (q + 1)) :
    (c + (2 - c) = 2) ∧
    (((q + 1) % 2 = 0 ∨ (∃ k : Int, c = 2 * k)) →
      (∃ m1 : Int, wMinus q c = 2 * m1 + 1) ∧
      (∃ m2 : Int, wPlus q c = 2 * m2 + 1)) ∧
    (∀ d : Nat, 1 ≤ d → d < g →
      lambdaPos q c d ≠ 0 ∧ lambdaNeg q c d ≠ 0) ∧
    (∀ d : Nat,
      lambdaPos q 1 d = ((d + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) + (d : Int) ∧
      lambdaNeg q 1 d = ((d + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) - (d : Int)) := by
  have hg_le : g ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hg_dvd
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hpar
    unfold wMinus wPlus
    rcases hpar with hq | ⟨k, hc2⟩
    · have hq2 : ((q + 1 : Nat) : Int) = 2 * (((q + 1) / 2 : Nat) : Int) := by omega
      have h1 : c * ((q + 1 : Nat) : Int) = 2 * (c * (((q + 1) / 2 : Nat) : Int)) := by
        rw [hq2, Int.mul_left_comm]
      have h2 : (2 - c) * ((q + 1 : Nat) : Int) = 2 * ((2 - c) * (((q + 1) / 2 : Nat) : Int)) := by
        rw [hq2, Int.mul_left_comm]
      exact ⟨⟨-(c * (((q + 1) / 2 : Nat) : Int)), by omega⟩,
             ⟨-((2 - c) * (((q + 1) / 2 : Nat) : Int)), by omega⟩⟩
    · have hc2' : 2 - c = 2 * (1 - k) := by omega
      have h1 : c * ((q + 1 : Nat) : Int) = 2 * (k * ((q + 1 : Nat) : Int)) := by
        rw [hc2, Int.mul_assoc]
      have h2 : (2 - c) * ((q + 1 : Nat) : Int) = 2 * ((1 - k) * ((q + 1 : Nat) : Int)) := by
        rw [hc2', Int.mul_assoc]
      exact ⟨⟨-(k * ((q + 1 : Nat) : Int)), by omega⟩,
             ⟨-((1 - k) * ((q + 1 : Nat) : Int)), by omega⟩⟩
  · intro d hd1 hdg
    have hd_lt : d < q + 1 := by omega
    unfold lambdaPos lambdaNeg
    exact ⟨linear_plus_rem_ne_zero (1 + c * (d : Int)) (q + 1) d hd1 hd_lt,
           linear_minus_rem_ne_zero (1 + (2 - c) * (d : Int)) (q + 1) d hd1 hd_lt⟩
  · intro d
    unfold lambdaPos lambdaNeg
    have h1 : (1 : Int) + 1 * (d : Int) = ((d + 1 : Nat) : Int) := by omega
    have h2 : (1 : Int) + (2 - 1) * (d : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
