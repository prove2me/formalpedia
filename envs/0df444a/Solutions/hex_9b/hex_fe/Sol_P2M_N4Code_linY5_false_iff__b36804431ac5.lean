-- Prove2me | solution 1 for P2M_N4Code_linY5_false_iff__b36804431ac5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:14.3758+00:00
-- url     : https://prove2.me/submissions/0522d7bf-56ce-4f0e-b9bf-e8bc0d9d1d84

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
import Theorems.hex_77.hex_e7.Thm_N4Code_linY5_weights_false
import Theorems.hex_60.hex_45.Thm_N4Code_linY5_false_weights
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d m : ℕ} (y : Word (n3 + n5 + n6))
    (hn3 : 0 < n3) (hpar : Even (n5 + n6)) (hm : n3 + n6 = 2 * m + 1)
    (ht : y ⟨0, by omega⟩ = false) (hd : dCode (linearCode n3 n5 n6) y = d)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) :
    linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ↔
      w_i (linearCode n3 n5 n6) 5 y = d - m ∧
      w_i (linearCode n3 n5 n6) 6 y = m - w_i (linearCode n3 n5 n6) 3 y ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2 := by
  let t0 : Fin (n3 + n5 + n6) := ⟨0, by omega⟩
  have hcol : linearCode n3 n5 n6 t0 = col3 := by
    simp [t0, linearCode, hn3]
  constructor
  · intro hy
    exact linY5_false_weights y t0 hcol ht hpar hm hy hd
  · intro hw
    let w3 := w_i (linearCode n3 n5 n6) 3 y
    let w5 := w_i (linearCode n3 n5 n6) 5 y
    let w6 := w_i (linearCode n3 n5 n6) 6 y
    have hw5m : w5 = d - m := by simpa [w5] using hw.1
    have hw6m : w6 = m - w3 := by simpa [w3, w6] using hw.2.1
    have hw5le : w5 ≤ n5 := by
      simpa [w5, linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
    have hw6le : w6 ≤ n6 := by
      simpa [w6, linear_count_6] using (w_i_le_count (linearCode n3 n5 n6) 6 y)
    have hw3le : w3 ≤ n3 := by
      simpa [w3, linear_count_3] using (w_i_le_count (linearCode n3 n5 n6) 3 y)
    have hw3leM : w3 ≤ m := by
      have h1 : 2 * w3 ≤ n3 + n5 - 2 := by omega
      have h2 : n3 + n5 - 2 ≤ 2 * m := by omega
      omega
    have hsumW : w3 + w6 = m := by omega
    have hdRow0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = w3 + w5 + w6 := by
      simpa [w3, w5, w6] using linear_dRow0 y
    have hdRow1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = w3 + (n5 - w5) + (n6 - w6) := by
      simpa [w3, w5, w6] using linear_dRow1 y
    have hdRow2 : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y = (n3 - w3) + w5 + (n6 - w6) := by
      simpa [w3, w5, w6] using linear_dRow2 y
    have hdRow3 : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y = (n3 - w3) + (n5 - w5) + w6 := by
      simpa [w3, w5, w6] using linear_dRow3 y
    have hd0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d := by
      rw [hdRow0]
      omega
    have hd2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
        dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
      rw [hdRow0, hdRow2]
      omega
    have hd1 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
      rw [hdRow0, hdRow1]
      omega
    have hd3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 2 ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
      rw [hdRow0, hdRow3]
      omega
    exact linY5_weights_false y t0 hcol ht hd2 hd1 hd3
end N4Code
