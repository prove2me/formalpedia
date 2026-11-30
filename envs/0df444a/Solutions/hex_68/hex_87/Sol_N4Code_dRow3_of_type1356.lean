-- Prove2me | solution 1 for N4Code.dRow3_of_type1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:37:15.175555+00:00
-- url     : https://prove2.me/submissions/5cdf8c82-e3e0-4b0a-876b-d4d40324ceb6

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_4a.hex_43.Thm_N4Code_count_eq_zero_of_not_type1356
import Theorems.hex_f2.hex_a8.Thm_N4Code_dRow_eq_sum
import Theorems.hex_9c.hex_52.Thm_N4Code_w_i_eq_zero_of_count_zero


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6) (y : Word n) :
    dRow C 3 y = (count C 1 - w_i C 1 y) + (count C 3 - w_i C 3 y) +
      (count C 5 - w_i C 5 y) + w_i C 6 y := by
  rw [dRow_eq_sum C (3 : Fin 4) y]
  change (∑ i ∈ Finset.Icc 0 15,
      if i.testBit 0 then count C i - w_i C i y else w_i C i y) =
    (count C 1 - w_i C 1 y) + (count C 3 - w_i C 3 y) +
      (count C 5 - w_i C 5 y) + w_i C 6 y
  have hsub : ({1, 3, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by decide
  have hzero : ∀ i ∈ Finset.Icc 0 15, i ∉ ({1, 3, 5, 6} : Finset ℕ) →
      (if i.testBit 0 then count C i - w_i C i y else w_i C i y) = 0 := by
    intro i hi hnot
    have h1 : i ≠ 1 := by intro h; exact hnot (by simp [h])
    have h3 : i ≠ 3 := by intro h; exact hnot (by simp [h])
    have h5 : i ≠ 5 := by intro h; exact hnot (by simp [h])
    have h6 : i ≠ 6 := by intro h; exact hnot (by simp [h])
    have hc : count C i = 0 := count_eq_zero_of_not_type1356 C htypes h1 h3 h5 h6
    have hw : w_i C i y = 0 := w_i_eq_zero_of_count_zero C i y hc
    by_cases hb : i.testBit 0 <;> simp [hb, hc, hw]
  rw [← Finset.sum_subset hsub hzero]
  simp [Finset.sum_insert, Finset.sum_singleton, Nat.testBit]
  ac_rfl
end N4Code
