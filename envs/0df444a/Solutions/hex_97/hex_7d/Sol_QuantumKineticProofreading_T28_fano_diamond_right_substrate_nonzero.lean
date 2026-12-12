-- Prove2me | solution 1 for QuantumKineticProofreading.T28_fano_diamond_right_substrate_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:42:57.342065+00:00
-- url     : https://prove2.me/submissions/9296cfc1-0746-43b9-ab2c-17d04f42b45f

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos
import Theorems.hex_20.hex_d8.Thm_QuantumKineticProofreading_int_sq_pos

open QuantumKineticProofreading

theorem solution (ga gb w : Int)
    (hga : 0 < ga) (hgb : 0 < gb) (hw : 0 < w) (hne : ga ≠ gb) :
    0 < fanoDiamondNum ga gb w := by
  unfold fanoDiamondNum
  have hw2 : 0 < w * w := int_mul_pos hw hw
  have hw4 : 0 < w * w * w * w := by
    have : w * w * w * w = (w * w) * (w * w) := by simp only [Int.mul_assoc]
    rw [this]; exact int_mul_pos hw2 hw2
  have hdiff : ga - gb ≠ 0 := by omega
  have hsq : 0 < (ga - gb) * (ga - gb) := int_sq_pos hdiff
  have hga2 : 0 < ga * ga := int_mul_pos hga hga
  have hgb2 : 0 < gb * gb := int_mul_pos hgb hgb
  have h1 : 0 < ga * ga * gb := int_mul_pos hga2 hgb
  have h2 : 0 < 2 * (ga * ga) := int_mul_pos (by omega) hga2
  have h3 : 0 < ga * (gb * gb) := int_mul_pos hga hgb2
  have h4 : 0 < 4 * ga * gb := int_mul_pos (int_mul_pos (by omega) hga) hgb
  have h5 : 0 < 8 * ga * (w * w) := int_mul_pos (int_mul_pos (by omega) hga) hw2
  have h6 : 0 < 4 * ga := int_mul_pos (by omega) hga
  have h7 : 0 < 2 * (gb * gb) := int_mul_pos (by omega) hgb2
  have h8 : 0 < 8 * gb * (w * w) := int_mul_pos (int_mul_pos (by omega) hgb) hw2
  have h9 : 0 < 4 * gb := int_mul_pos (by omega) hgb
  have h10 : 0 < 16 * (w * w) := int_mul_pos (by omega) hw2
  have hpoly : 0 < ga * ga * gb + 2 * (ga * ga) + ga * (gb * gb) + 4 * ga * gb + 8 * ga * (w * w) +
      4 * ga + 2 * (gb * gb) + 8 * gb * (w * w) + 4 * gb + 16 * (w * w) + 2 := by omega
  exact int_mul_pos (int_mul_pos (int_mul_pos (by omega) hw4) hsq) hpoly
