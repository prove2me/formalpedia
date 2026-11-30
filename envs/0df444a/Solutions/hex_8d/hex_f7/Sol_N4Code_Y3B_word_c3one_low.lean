-- Prove2me | solution 1 for N4Code.Y3B_word_c3one_low
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:55:40.07165+00:00
-- url     : https://prove2.me/submissions/8b0e6eb2-a1bd-4334-bc44-0f11d0162391

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_c5.hex_cf.Thm_N4Code_Y3_iff_col1
import Theorems.hex_b2.hex_c8.Thm_N4Code_dRow0_of_type1356
import Theorems.hex_1b.hex_0b.Thm_N4Code_dRow1_of_type1356
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_68.hex_87.Thm_N4Code_dRow3_of_type1356
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hyt : y t = true)
    (hw3 : w_i C 3 y = 0)
    (hw1pos : 1 ≤ w_i C 1 y)
    (hw5 : 2 * w_i C 5 y + 1 = count C 5)
    (hw6ge : count C 6 + 1 ≤ 2 * w_i C 6 y)
    (hw16 : 2 * w_i C 1 y + count C 6 ≤ 2 * w_i C 6 y + count C 1 + 1) :
    Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ n / 2 + 1 := by
  have hw1le : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
  have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  have hd0 : dRow C 0 y = w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 6 y :=
    dRow0_of_type1356 C htypes y
  have hd1 : dRow C 1 y = w_i C 1 y + w_i C 3 y + (count C 5 - w_i C 5 y) +
      (count C 6 - w_i C 6 y) := dRow1_of_type1356 C htypes y
  have hd2' : dRow C 2 y = w_i C 1 y + (1 - w_i C 3 y) + w_i C 5 y +
      (count C 6 - w_i C 6 y) := by
    rw [dRow2_of_type1356 C htypes y, h3]
  have hd3 : dRow C 3 y = (count C 1 - w_i C 1 y) + (1 - w_i C 3 y) +
      (count C 5 - w_i C 5 y) + w_i C 6 y := by
    rw [dRow3_of_type1356 C htypes y, h3]
  have hd1le0 : dRow C 1 y ≤ dRow C 0 y := by
    rw [hd0, hd1]
    omega
  have hd2eq1 : dRow C 2 y = dRow C 1 y := by
    rw [hd2', hd1]
    omega
  have hd3ge1 : dRow C 1 y ≤ dRow C 3 y := by
    rw [hd1, hd3]
    omega
  have hy3 : Y3 C t y := (Y3_iff_col1 C t y hcol).2 ⟨hyt, by
      rw [Nat.min_eq_right hd1le0]
      exact hd3ge1, by
      rw [Nat.min_eq_right hd1le0]
      exact hd2eq1⟩
  have hdCode : dCode C y = dRow C 2 y := by
    unfold dCode
    rw [show hammingDist (row0 C) y = dRow C 0 y by rfl]
    rw [show hammingDist (row1 C) y = dRow C 1 y by rfl]
    rw [show hammingDist (row2 C) y = dRow C 2 y by rfl]
    rw [show hammingDist (row3 C) y = dRow C 3 y by rfl]
    have hd2le3 : dRow C 2 y ≤ dRow C 3 y := by rw [hd2eq1]; exact hd3ge1
    have hd2le1 : dRow C 2 y ≤ dRow C 1 y := le_of_eq hd2eq1
    have hd2le0 : dRow C 2 y ≤ dRow C 0 y := le_trans hd2le1 hd1le0
    rw [Nat.min_eq_left hd2le3, Nat.min_eq_right hd2le1, Nat.min_eq_right hd2le0]
  have hd2le : dRow C 2 y ≤ n / 2 + 1 := by
    have hsum : count C 1 + count C 5 + count C 6 = n - 1 := by
      have h4 : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        calc
          count C 1 + count C 3 + count C 5 + count C 6
              = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
                simp [Finset.sum_insert]
                omega
          _ = n := htotal
      rw [h3] at h4
      omega
    have h2d2 : 2 * dRow C 2 y ≤ n + 1 := by
      rw [hd2', hw3]
      omega
    have hd2le' : dRow C 2 y ≤ (n + 1) / 2 := by
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [mul_comm] using h2d2)
    have hle : (n + 1) / 2 ≤ n / 2 + 1 := by omega
    exact le_trans hd2le' hle
  have hd2ge1 : 1 ≤ dRow C 2 y := by
    rw [hd2', hw3]
    omega
  exact ⟨hy3, by rw [hdCode]; exact hd2ge1, by rw [hdCode]; exact hd2le⟩
end N4Code
