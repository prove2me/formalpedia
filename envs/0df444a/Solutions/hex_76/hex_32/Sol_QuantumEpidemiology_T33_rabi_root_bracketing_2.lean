-- Prove2me | solution 2 for QuantumEpidemiology.T33_rabi_root_bracketing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:29:04.475156+00:00
-- url     : https://prove2.me/submissions/b408ed15-c691-4c21-9cd0-b14ad451f2ae

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (c w : Int) (hc : 0 < c) (hw : 0 < w) :
    (c * c * c - 2 * c * c * c + 4 * c * (w * w) - 4 * c * (w * w) < 0) ∧
    (0 < 2 * (c * c * c) - 2 * (c * c * c) + 2 * c * (w * w) - c * (w * w)) := by
  have hc3 : 0 < c * c * c := mul_pos_int (mul_pos_int hc hc) hc
  have hcw2 : 0 < c * (w * w) := mul_pos_int hc (mul_pos_int hw hw)
  have h2c : 2 * c * c * c = 2 * (c * c * c) := by rw [Int.mul_assoc 2 c c, Int.mul_assoc 2 (c * c) c]
  have h2w : 2 * c * (w * w) = 2 * (c * (w * w)) := by rw [Int.mul_assoc]
  rw [h2c, h2w]
  refine ⟨by omega, by omega⟩
