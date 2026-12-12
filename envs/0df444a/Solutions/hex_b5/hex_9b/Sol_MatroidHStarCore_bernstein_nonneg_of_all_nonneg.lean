-- Prove2me | solution 1 for MatroidHStarCore.bernstein_nonneg_of_all_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:38:03.483476+00:00
-- url     : https://prove2.me/submissions/cf26666e-65d0-4525-a15c-e6c20a9bfc54

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_a1.hex_48.Thm_MatroidHStarCore_evalHomog_eq_evalBernstein
import Theorems.hex_12.hex_34.Thm_MatroidHStarCore_foldl_range_eq_sumRange
import Theorems.hex_6f.hex_e0.Thm_MatroidHStarCore_int_pow_nonneg
import Theorems.hex_ac.hex_72.Thm_MatroidHStarCore_list_getD_eq_getElem
import Theorems.hex_c9.hex_aa.Thm_MatroidHStarCore_sumRange_nonneg

open MatroidHStarCore

theorem solution (D : Nat) (p : List Int)
    (hall : (bernsteinWeights D p).all (fun v => decide (0 ≤ v)) = true)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog D p x (x + y) := by
  rw [evalHomog_eq_evalBernstein]
  unfold evalBernstein
  rw [foldl_range_eq_sumRange]
  apply sumRange_nonneg
  intro j hj
  have hlen : j < (bernsteinWeights D p).length := by unfold bernsteinWeights; simp; omega
  have hbj : 0 ≤ (bernsteinWeights D p).getD j 0 := by
    rw [list_getD_eq_getElem _ _ hlen]
    have hmem : (bernsteinWeights D p)[j] ∈ bernsteinWeights D p := List.getElem_mem hlen
    have hall' := List.all_eq_true.mp hall _ hmem
    exact of_decide_eq_true hall'
  exact Int.mul_nonneg (Int.mul_nonneg hbj (int_pow_nonneg x hx j)) (int_pow_nonneg y hy (D - j))
