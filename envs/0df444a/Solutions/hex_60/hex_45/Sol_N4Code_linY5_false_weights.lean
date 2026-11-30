-- Prove2me | solution 1 for N4Code.linY5_false_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:27.131802+00:00
-- url     : https://prove2.me/submissions/98c416ce-1199-4b6e-a345-d85de36d0c73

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
import Theorems.hex_f9.hex_d7.Thm_N4Code_linY5_false_relations
import Theorems.hex_49.hex_14.Thm_N4Code_even_add_ge_odd_add_two
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d m : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false)
    (hpar : Even (n5 + n6)) (hm : n3 + n6 = 2 * m + 1)
    (hy : linY5 (linearCode n3 n5 n6) t y)
    (hd : dCode (linearCode n3 n5 n6) y = d) :
    w_i (linearCode n3 n5 n6) 5 y = d - m ∧
      w_i (linearCode n3 n5 n6) 6 y = m - w_i (linearCode n3 n5 n6) 3 y ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2 := by
  let w3 := w_i (linearCode n3 n5 n6) 3 y
  let w5 := w_i (linearCode n3 n5 n6) 5 y
  let w6 := w_i (linearCode n3 n5 n6) 6 y
  have hrel := linY5_false_relations y t hcol ht hy
  rcases hrel with ⟨hdRow2, hdRow1, hdRow3⟩
  have hw5le : w5 ≤ n5 := by
    simpa [w5, linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
  have hw6le : w6 ≤ n6 := by
    simpa [w6, linear_count_6] using (w_i_le_count (linearCode n3 n5 n6) 6 y)
  have hw3le : w3 ≤ n3 := by
    simpa [w3, linear_count_3] using (w_i_le_count (linearCode n3 n5 n6) 3 y)
  have hdRow0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = w3 + w5 + w6 := by
    simpa [w3, w5, w6] using linear_dRow0 y
  have hdRow1' : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = w3 + (n5 - w5) + (n6 - w6) := by
    simpa [w3, w5, w6] using linear_dRow1 y
  have hdRow2' : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y = (n3 - w3) + w5 + (n6 - w6) := by
    simpa [w3, w5, w6] using linear_dRow2 y
  have hdRow3' : dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y = (n3 - w3) + (n5 - w5) + w6 := by
    simpa [w3, w5, w6] using linear_dRow3 y
  have hdRow0d : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d := by
    have hleO : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
        dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by omega
    have hleP : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
        dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := hdRow1
    have hminO : linO (linearCode n3 n5 n6) y =
        dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by
      unfold linO
      rw [min_eq_left hleO]
    have hminP : linP (linearCode n3 n5 n6) y ≥
        dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 := by
      unfold linP
      have h1 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 ≤
          min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
            (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) := by
        apply le_min
        · exact hdRow1
        · omega
      exact h1
    have hdC : dCode (linearCode n3 n5 n6) y =
        dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := by
      change min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
          (min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
            (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y))) =
          dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y
      have hle : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
          min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
            (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y)) := by
        apply le_min
        · omega
        · apply le_min
          · omega
          · omega
      rw [min_eq_left hle]
    rwa [hdC] at hd
  have hsumW : w3 + w6 = m := by
    have h1 : w3 + w5 + w6 + 1 = (n3 - w3) + w5 + (n6 - w6) := by
      calc
        w3 + w5 + w6 + 1 = dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 := by
          rw [hdRow0]
        _ = dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := hdRow2
        _ = (n3 - w3) + w5 + (n6 - w6) := hdRow2'
    have h2 : 2 * (w3 + w6) + 1 = n3 + n6 := by omega
    have h3 : 2 * (w3 + w6) = 2 * m := by omega
    omega
  have hw3leM : w3 ≤ m := by omega
  have hsum5m : w5 + m = d := by
    calc
      w5 + m = w5 + (w3 + w6) := by rw [hsumW]
      _ = w3 + w5 + w6 := by omega
      _ = dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y := hdRow0.symm
      _ = d := hdRow0d
  have hw5 : w5 = d - m := by omega
  have hw6 : w6 = m - w3 := by omega
  have hdge : m ≤ d := by omega
  constructor
  · simpa [w5] using hw5
  · constructor
    · simpa [w6] using hw6
    · constructor
      · have hge1 : d + 1 ≤ dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by omega
        have hge2 : 2 * w3 + (n5 + n6) ≥ 2 * d + 2 := by
          rw [hdRow1'] at hge1
          have hge' : 2 * w3 + (n5 + n6) ≥ 2 * d + 1 := by omega
          exact even_add_ge_odd_add_two ⟨w3, by ring⟩ hpar hge'
        simpa [w3] using hge2
      · have hge3 : d + 2 ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by omega
        have hle3 : 2 * w3 + 2 * d ≤ n3 + n5 + 2 * m - 2 := by
          rw [hdRow3'] at hge3
          omega
        simpa [w3] using hle3
end N4Code
