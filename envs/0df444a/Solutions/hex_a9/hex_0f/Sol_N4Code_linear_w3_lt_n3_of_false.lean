-- Prove2me | solution 1 for N4Code.linear_w3_lt_n3_of_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:42.284826+00:00
-- url     : https://prove2.me/submissions/fefa6282-5775-4d35-9f62-f3507f86117a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false) :
    w_i (linearCode n3 n5 n6) 3 y < n3 := by
  have hsub : (fiber (linearCode n3 n5 n6) 3).filter (fun u => y u = true) ⊆
      (fiber (linearCode n3 n5 n6) 3).erase t := by
    intro u hu
    have hu1 : u ∈ fiber (linearCode n3 n5 n6) 3 := (Finset.mem_filter.mp hu).1
    have hu2 : y u = true := (Finset.mem_filter.mp hu).2
    have hut : u ≠ t := by
      intro hut
      subst u
      simp [ht] at hu2
    exact Finset.mem_erase.mpr ⟨hut, hu1⟩
  have hcard : w_i (linearCode n3 n5 n6) 3 y ≤
      ((fiber (linearCode n3 n5 n6) 3).erase t).card := by
    rw [w_i_eq_card_onesOn]
    unfold onesOn
    exact Finset.card_le_card hsub
  have hmem : t ∈ fiber (linearCode n3 n5 n6) 3 := by
    simp [fiber, hcol, colVal_col3]
  have hn3pos : 0 < n3 := by
    have hpos : 0 < (fiber (linearCode n3 n5 n6) 3).card :=
      Finset.card_pos.mpr ⟨t, hmem⟩
    rw [fiber_card_eq_count, linear_count_3] at hpos
    exact hpos
  have hcard' : ((fiber (linearCode n3 n5 n6) 3).erase t).card < n3 := by
    rw [Finset.card_erase_of_mem hmem, fiber_card_eq_count, linear_count_3]
    omega
  omega
end N4Code
