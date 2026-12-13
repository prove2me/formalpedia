-- Prove2me | solution 2 for QuantumKExtendibility.werner_bose_gap_strictness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:33.00565+00:00
-- url     : https://prove2.me/submissions/f6115e7d-97d7-4af7-9632-c41fab3f6dad

import Mathlib
import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility
theorem solution (d k : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    1 ≤ min k (d - 1) ∧
    (1 < min k (d - 1) ↔ (3 ≤ d ∧ 2 ≤ k)) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
