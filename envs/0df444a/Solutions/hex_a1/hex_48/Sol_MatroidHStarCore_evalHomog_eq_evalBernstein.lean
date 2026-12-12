-- Prove2me | solution 1 for MatroidHStarCore.evalHomog_eq_evalBernstein
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:37:46.831426+00:00
-- url     : https://prove2.me/submissions/c76138c2-6a56-4544-b92c-273924f33ac8

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_12.hex_34.Thm_MatroidHStarCore_foldl_range_eq_sumRange
import Theorems.hex_80.hex_c7.Thm_MatroidHStarCore_int_binomial_theorem
import Theorems.hex_ac.hex_72.Thm_MatroidHStarCore_list_getD_eq_getElem
import Theorems.hex_17.hex_79.Thm_MatroidHStarCore_sumRange_congr
import Theorems.hex_2c.hex_be.Thm_MatroidHStarCore_sumRange_mul_left
import Theorems.hex_45.hex_71.Thm_MatroidHStarCore_sumRange_mul_right
import Theorems.hex_b8.hex_32.Thm_MatroidHStarCore_sumRange_triangle_swap

open MatroidHStarCore

theorem solution (D : Nat) (p : List Int) (x y : Int) :
    evalHomog D p x (x + y) = evalBernstein D (bernsteinWeights D p) x y := by
  unfold evalHomog evalBernstein
  rw [foldl_range_eq_sumRange, foldl_range_eq_sumRange]
  have hlhs : sumRange (D + 1) (fun i => p.getD i 0 * x ^ i * (x + y) ^ (D - i)) =
      sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r =>
        p.getD i 0 * (binom (D - i) r : Int) * x ^ (i + r) * y ^ (D - (i + r)))) := by
    apply sumRange_congr
    intro i hi
    rw [int_binomial_theorem (D - i) x y, ← sumRange_mul_left]
    have hsub : D - i + 1 = D + 1 - i := by omega
    rw [hsub]
    apply sumRange_congr
    intro r hr
    have hpow : x ^ (i + r) = x ^ i * x ^ r := Int.pow_add x i r
    have hsub2 : D - i - r = D - (i + r) := by omega
    rw [hpow, hsub2]
    ac_rfl
  rw [hlhs]
  have hswap := sumRange_triangle_swap D (fun i j =>
    p.getD i 0 * (binom (D - i) (j - i) : Int) * x ^ j * y ^ (D - j))
  have hlhs2 : sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r =>
      p.getD i 0 * (binom (D - i) r : Int) * x ^ (i + r) * y ^ (D - (i + r)))) =
      sumRange (D + 1) (fun i => sumRange (D + 1 - i) (fun r =>
        p.getD i 0 * (binom (D - i) ((i + r) - i) : Int) * x ^ (i + r) * y ^ (D - (i + r)))) := by
    apply sumRange_congr; intro i _; apply sumRange_congr; intro r _
    simp
  rw [hlhs2, hswap]
  apply sumRange_congr
  intro j hj
  have hget : (bernsteinWeights D p).getD j 0 =
      sumRange (j + 1) (fun i => p.getD i 0 * (binom (D - i) (j - i) : Int)) := by
    unfold bernsteinWeights
    have hjlt : j < ((List.range (D + 1)).map (fun j =>
        (List.range (j + 1)).foldl (fun acc i => acc + p.getD i 0 * (binom (D - i) (j - i) : Int)) 0)).length := by
      simp; omega
    rw [list_getD_eq_getElem _ _ hjlt, List.getElem_map, List.getElem_range]
    exact foldl_range_eq_sumRange (j + 1) _
  rw [hget, ← sumRange_mul_right, ← sumRange_mul_right]
