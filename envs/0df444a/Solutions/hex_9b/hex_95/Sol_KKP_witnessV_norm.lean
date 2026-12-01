-- Prove2me | solution 1 for KKP.witnessV_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:07.584551+00:00
-- url     : https://prove2.me/submissions/8b34a86a-422d-43a6-8ca8-a014617064dc

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    witnessV s ⬝ᵥ witnessV s = (s : ℝ) * (37 * (s : ℝ) - 1) := by
  have heq (a : Fin s) :
      (if a.val = 0 then (s : ℝ) - 1 else -1) ^ 2 =
        (if a.val = 0 then (s : ℝ) ^ 2 - 2 * (s : ℝ) else 0) + 1 := by
    split_ifs <;> ring
  have hsum : (∑ a : Fin s, (if a.val = 0 then (s : ℝ) - 1 else -1) ^ 2) =
      (s : ℝ) ^ 2 - (s : ℝ) := by
    simp_rw [heq]
    rw [Finset.sum_add_distrib, sum_zero_coordinate s hs]
    simp
    ring
  have hsum' : (∑ a : Fin s, if a.val = 0 then ((s : ℝ) - 1) ^ 2 else 1) =
      (s : ℝ) ^ 2 - (s : ℝ) := by simpa only [ite_pow, neg_one_sq] using hsum
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, witnessV]
  simp only [← pow_two, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  norm_num [Fin.sum_univ_succ, hsum']
  ring
end KKP
