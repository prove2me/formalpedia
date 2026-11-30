-- Prove2me | solution 1 for N4Code.class1_alpha5_dist_eq_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:41.056282+00:00
-- url     : https://prove2.me/submissions/faac5e45-ba48-4efa-85c0-07ae6c1b561f

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_50.hex_af.Thm_N4Code_Y5_iff_col1
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_68.hex_87.Thm_N4Code_dRow3_of_type1356
import Theorems.hex_9c.hex_52.Thm_N4Code_w_i_eq_zero_of_count_zero
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (y : Word n) (hy : Y5 C t y) :
    dCode C y = (n - 1) / 2 := by
  rcases (Y5_iff_col1 C t y hcol).1 hy with ⟨_hyt, hmin, hd2⟩
  have hd3d0 : dRow C 3 y ≤ dRow C 0 y := by
    have hle0 : dRow C 3 y + 2 ≤ dRow C 0 y := le_trans hmin (Nat.min_le_left _ _)
    omega
  have hd3d1 : dRow C 3 y ≤ dRow C 1 y := by
    have hle1 : dRow C 3 y + 2 ≤ dRow C 1 y := le_trans hmin (Nat.min_le_right _ _)
    omega
  have hd3d2 : dRow C 3 y < dRow C 2 y := by
    rw [hd2]
    omega
  have hdCode : dCode C y = dRow C 3 y := by
    unfold dCode
    rw [show hammingDist (row0 C) y = dRow C 0 y by rfl]
    rw [show hammingDist (row1 C) y = dRow C 1 y by rfl]
    rw [show hammingDist (row2 C) y = dRow C 2 y by rfl]
    rw [show hammingDist (row3 C) y = dRow C 3 y by rfl]
    rw [Nat.min_eq_right (le_of_lt hd3d2), Nat.min_eq_right hd3d1, Nat.min_eq_right hd3d0]
  have hw3 : w_i C 3 y = 0 := w_i_eq_zero_of_count_zero C 3 y h3
  have hw1le : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
  have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  have hd2' : dRow C 2 y = w_i C 1 y + (count C 3 - w_i C 3 y) + w_i C 5 y +
      (count C 6 - w_i C 6 y) := dRow2_of_type1356 C htypes y
  have hd3' : dRow C 3 y = (count C 1 - w_i C 1 y) + (count C 3 - w_i C 3 y) +
      (count C 5 - w_i C 5 y) + w_i C 6 y := dRow3_of_type1356 C htypes y
  have hmain : 2 * w_i C 6 y =
      2 * w_i C 1 y + 2 * w_i C 5 y + count C 6 - count C 1 - count C 5 - 1 := by
    have hd2d3 : dRow C 2 y = dRow C 3 y + 1 := hd2
    rw [hd2', hd3', hw3, h3] at hd2d3
    omega
  have h2d3 : 2 * dRow C 3 y = n - 1 := by
    have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
      calc
        count C 1 + count C 3 + count C 5 + count C 6
            = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
              simp [Finset.sum_insert]
              omega
        _ = n := htotal
    rw [hd3', hw3, h3]
    rw [h3] at hsum
    omega
  have hdiv : dRow C 3 y = (n - 1) / 2 := by
    rw [← h2d3]
    rw [Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hdCode, hdiv]
end N4Code
