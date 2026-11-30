-- Prove2me | solution 1 for N4Code.goodWords_card_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:38:43.152776+00:00
-- url     : https://prove2.me/submissions/35fa68e2-3181-4237-b9bf-21612b25db88

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_4a.hex_43.Thm_N4Code_count_eq_zero_of_not_type1356
import Theorems.hex_dc.hex_f8.Thm_N4Code_goodTuples_card
import Theorems.hex_69.hex_10.Thm_N4Code_goodWords_card


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h1 : count C 1 = 1) (k3 k5 k6 : ℕ) :
    (GoodWords C (fun i => if i = 1 then 1 else if i = 3 then k3 else
      if i = 5 then k5 else if i = 6 then k6 else 0)).card =
      Nat.choose (count C 3) k3 * Nat.choose (count C 5) k5 * Nat.choose (count C 6) k6 := by
  let k : ℕ → ℕ := fun i => if i = 1 then 1 else if i = 3 then k3 else
    if i = 5 then k5 else if i = 6 then k6 else 0
  rw [goodWords_card C k, goodTuples_card C k]
  have hsub : ({1, 3, 5, 6} : Finset ℕ) ⊆ Finset.Icc 0 15 := by decide
  have hzero : ∀ i ∈ Finset.Icc 0 15, i ∉ ({1, 3, 5, 6} : Finset ℕ) →
      Nat.choose (count C i) (k i) = 1 := by
    intro i hi hnot
    have h1' : i ≠ 1 := by intro h; exact hnot (by simp [h])
    have h3 : i ≠ 3 := by intro h; exact hnot (by simp [h])
    have h5 : i ≠ 5 := by intro h; exact hnot (by simp [h])
    have h6 : i ≠ 6 := by intro h; exact hnot (by simp [h])
    have hc : count C i = 0 := count_eq_zero_of_not_type1356 C htypes h1' h3 h5 h6
    have hk : k i = 0 := by simp [k, h1', h3, h5, h6]
    simp [hc, hk]
  rw [← Finset.prod_subset hsub hzero]
  change (∏ i ∈ ({1, 3, 5, 6} : Finset ℕ), Nat.choose (count C i) (k i)) =
    Nat.choose (count C 3) k3 * Nat.choose (count C 5) k5 * Nat.choose (count C 6) k6
  simp [Finset.prod_insert, Finset.prod_singleton, k, h1]
  ring
end N4Code
