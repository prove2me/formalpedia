-- Prove2me | solution 1 for LiebMarcus.thm_real_phase_transition_amgm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:47:28.458028+00:00
-- url     : https://prove2.me/submissions/db678a98-03ae-4e18-b621-35985077cc3c

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_11.hex_e7.Thm_LiebMarcus_int_le_of_sq_le
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (R S A B Delta X : Int)
    (hR : 0 ≤ R) (hDelta : 0 ≤ Delta) (hS : 0 < S)
    (h1 : R ≤ A * Delta + B * X)
    (h2 : X * X * S ≤ R * Delta) :
    R * S ≤ (2 * A * S + B * B) * Delta := by
  have hamgm : 2 * (B * X * S) ≤ R * S + B * B * Delta := by
    have hRS0 : 0 ≤ R * S := Int.mul_nonneg hR (by omega)
    have hBD0 : 0 ≤ B * B * Delta := Int.mul_nonneg (int_sq_nonneg B) hDelta
    by_cases hBX : B * X * S ≤ 0
    · omega
    · have hsq1 : (2 * (B * X * S)) * (2 * (B * X * S)) =
          4 * (B * B * S) * (X * X * S) := by
        let u := B * X * S
        have e1 : (2 * u) * (2 * u) = 4 * (u * u) := by
          rw [Int.mul_assoc 2 u (2 * u), Int.mul_left_comm u 2 u, ← Int.mul_assoc 2 2]; rfl
        have e2 : u * u = (B * B * S) * (X * X * S) := by
          dsimp only [u]
          have t1 : (B * X) * (B * X) = (B * B) * (X * X) := by
            rw [Int.mul_assoc B X (B * X), ← Int.mul_assoc X B X, Int.mul_comm X B,
                Int.mul_assoc B X X, ← Int.mul_assoc B B (X * X)]
          have t2 : (B * X * S) * (B * X * S) = ((B * X) * (B * X)) * (S * S) := by
            rw [Int.mul_assoc (B * X) S (B * X * S), ← Int.mul_assoc S (B * X) S,
                Int.mul_comm S (B * X), Int.mul_assoc (B * X) S S,
                ← Int.mul_assoc (B * X) (B * X) (S * S)]
          have t3 : (B * B * S) * (X * X * S) = ((B * B) * (X * X)) * (S * S) := by
            rw [Int.mul_assoc (B * B) S (X * X * S), ← Int.mul_assoc S (X * X) S,
                Int.mul_comm S (X * X), Int.mul_assoc (X * X) S S,
                ← Int.mul_assoc (B * B) (X * X) (S * S)]
          rw [t2, t1, t3]
        rw [e1, e2, ← Int.mul_assoc 4 (B * B * S) (X * X * S)]
      have hB2S : 0 ≤ 4 * (B * B * S) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (int_sq_nonneg B) (by omega))
      have hsq2 : 4 * (B * B * S) * (X * X * S) ≤ 4 * (B * B * S) * (R * Delta) :=
        Int.mul_le_mul_of_nonneg_left h2 hB2S
      have hsq3 : 4 * (B * B * S) * (R * Delta) ≤
          (R * S + B * B * Delta) * (R * S + B * B * Delta) := by
        have hdiff0 := int_sq_nonneg (R * S - B * B * Delta)
        have hid : (R * S + B * B * Delta) * (R * S + B * B * Delta) -
            (R * S - B * B * Delta) * (R * S - B * B * Delta) =
            4 * ((R * S) * (B * B * Delta)) := by
          let P := R * S; let Q := B * B * Delta
          change (P + Q) * (P + Q) - (P - Q) * (P - Q) = 4 * (P * Q)
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_comm Q P]
          omega
        have hperm : 4 * (B * B * S) * (R * Delta) = 4 * ((R * S) * (B * B * Delta)) := by
          have t1 : (B * B * S) * (R * Delta) = (R * S) * (B * B * Delta) := by
            rw [Int.mul_comm (B * B * S) (R * Delta),
                Int.mul_assoc R Delta (B * B * S), Int.mul_comm Delta (B * B * S),
                Int.mul_assoc (B * B) S Delta, Int.mul_comm S Delta,
                ← Int.mul_assoc (B * B) Delta S, Int.mul_comm (B * B * Delta) S,
                ← Int.mul_assoc R S (B * B * Delta)]
          rw [Int.mul_assoc 4 (B * B * S) (R * Delta), t1]
        omega
      exact int_le_of_sq_le (2 * (B * X * S)) (R * S + B * B * Delta) (by omega) (by omega) (by omega)
  have hm1 : (2 * S) * R ≤ (2 * S) * (A * Delta + B * X) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  rw [Int.mul_add] at hm1
  have eL : (2 * S) * R = 2 * (R * S) := by rw [Int.mul_assoc, Int.mul_comm S R]
  have eR1 : (2 * S) * (A * Delta) = 2 * A * S * Delta := by
    rw [Int.mul_assoc 2 S (A * Delta), Int.mul_left_comm S A Delta,
        ← Int.mul_assoc 2 A (S * Delta), ← Int.mul_assoc (2 * A) S Delta]
  have eR2 : (2 * S) * (B * X) = 2 * (B * X * S) := by
    rw [Int.mul_assoc 2 S (B * X), Int.mul_comm S (B * X)]
  have eGoal : (2 * A * S + B * B) * Delta = 2 * A * S * Delta + B * B * Delta :=
    Int.add_mul (2 * A * S) (B * B) Delta
  omega
