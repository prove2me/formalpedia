-- Prove2me | solution 1 for QuantumKineticProofreading.T29_fano_diamond_dephasing_leakage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:43:13.865608+00:00
-- url     : https://prove2.me/submissions/abd8e4b5-bf1c-4dcf-9c32-e2bd03f499f9

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (gphi w : Int) (hgp : 0 < gphi) (hw : 0 < w) :
    0 < 8 * gphi * (w * w * w * w) ∧
    0 < (gphi + 8 * (w * w) + 1) * (gphi * gphi + 4 * gphi * (w * w) + 2 * gphi + 8 * (w * w) + 1) := by
  have hw2 : 0 < w * w := int_mul_pos hw hw
  have hw4 : 0 < w * w * w * w := by
    have : w * w * w * w = (w * w) * (w * w) := by simp only [Int.mul_assoc]
    rw [this]; exact int_mul_pos hw2 hw2
  have hnum : 0 < 8 * gphi * (w * w * w * w) := int_mul_pos (int_mul_pos (by omega) hgp) hw4
  have hd1 : 0 < gphi + 8 * (w * w) + 1 := by omega
  have hgp2 : 0 < gphi * gphi := int_mul_pos hgp hgp
  have h4 : 0 < 4 * gphi * (w * w) := int_mul_pos (int_mul_pos (by omega) hgp) hw2
  have hd2 : 0 < gphi * gphi + 4 * gphi * (w * w) + 2 * gphi + 8 * (w * w) + 1 := by omega
  exact ⟨hnum, int_mul_pos hd1 hd2⟩
