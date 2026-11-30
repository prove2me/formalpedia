-- Prove2me | solution 1 for N4Code.linY3_true_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:56.164133+00:00
-- url     : https://prove2.me/submissions/7397510a-1776-4a3f-a5e6-d898a652e67c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_7a.hex_e0.Thm_N4Code_linY3_true_implies
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true)
    (_hpar : Even (n5 + n6))
    (hy : linY3 (linearCode n3 n5 n6) t y)
    (hd : dCode (linearCode n3 n5 n6) y = d) :
    w_i (linearCode n3 n5 n6) 3 y = d - (n5 + n6) / 2 ∧
      w_i (linearCode n3 n5 n6) 6 y = (n5 + n6) / 2 - w_i (linearCode n3 n5 n6) 5 y ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * d - n3 - n6 ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≤ n3 + 2 * n5 + n6 - 2 * d := by
  let w3 := w_i (linearCode n3 n5 n6) 3 y
  let w5 := w_i (linearCode n3 n5 n6) 5 y
  let w6 := w_i (linearCode n3 n5 n6) 6 y
  have hY := linY3_true_implies y t hcol ht hy
  have hw5le : w5 ≤ n5 := by
    simpa [w5, linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
  have hw6le : w6 ≤ n6 := by
    simpa [w6, linear_count_6] using (w_i_le_count (linearCode n3 n5 n6) 6 y)
  have hw3le : w3 ≤ n3 := by
    simpa [w3, linear_count_3] using (w_i_le_count (linearCode n3 n5 n6) 3 y)
  have hdRow0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = w3 + w5 + w6 := by
    simpa [w3, w5, w6] using linear_dRow0 y
  have hdRow1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = w3 + (n5 - w5) + (n6 - w6) := by
    simpa [w3, w5, w6] using linear_dRow1 y
  have hdRow2 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y = (n3 - w3) + w5 + (n6 - w6) := by
    simpa [w3, w5, w6] using linear_dRow2 y
  have hdRow3 : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y = (n3 - w3) + (n5 - w5) + w6 := by
    simpa [w3, w5, w6] using linear_dRow3 y
  have hdCode : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d := by
    have hle : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
          (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y)) := by
      apply le_min
      · exact le_of_eq hY.1
      · apply le_min
        · exact hY.2.1
        · exact hY.2.2
    have hmin : min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
        (min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
          (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y))) =
        dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by
      rw [min_eq_left hle]
    have hdC : dCode (linearCode n3 n5 n6) y = dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by
      change min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
          (min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
            (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y))) =
          dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y
      exact hmin
    rwa [hdC] at hd
  have hsum : w5 + w6 = (n5 + n6) / 2 := by
    have hw : w3 + w5 + w6 = w3 + (n5 - w5) + (n6 - w6) := by
      calc
        w3 + w5 + w6 = dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := hdRow0.symm
        _ = dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := hY.1
        _ = w3 + (n5 - w5) + (n6 - w6) := hdRow1
    have h2 : 2 * (w5 + w6) = n5 + n6 := by omega
    have h2' : (n5 + n6) / 2 = w5 + w6 := by
      rw [← h2, Nat.mul_div_right (w5 + w6) (by decide : 0 < 2)]
    exact h2'.symm
  have hw3 : w3 = d - (n5 + n6) / 2 := by
    have : w3 + (w5 + w6) = d := by
      calc
        w3 + (w5 + w6) = w3 + w5 + w6 := by omega
        _ = dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := hdRow0.symm
        _ = d := hdCode
    omega
  have hw6 : w6 = (n5 + n6) / 2 - w5 := by
    have : w5 + w6 = (n5 + n6) / 2 := hsum
    omega
  have hge2' : 2 * w5 ≥ 2 * d - n3 - n6 := by
    have h3ge : (n3 - w3) + w5 + (n6 - w6) ≥ d := by
      calc
        (n3 - w3) + w5 + (n6 - w6) = dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := hdRow2.symm
        _ ≥ dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := hY.2.1
        _ = d := hdCode
    omega
  have hge3' : 2 * w5 ≤ n3 + 2 * n5 + n6 - 2 * d := by
    have h4ge : (n3 - w3) + (n5 - w5) + w6 ≥ d := by
      calc
        (n3 - w3) + (n5 - w5) + w6 = dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := hdRow3.symm
        _ ≥ dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := hY.2.2
        _ = d := hdCode
    omega
  constructor
  · exact hw3
  · constructor
    · exact hw6
    · constructor
      · simpa [w3, w5, w6] using hge2'
      · simpa [w3, w5, w6] using hge3'
end N4Code
