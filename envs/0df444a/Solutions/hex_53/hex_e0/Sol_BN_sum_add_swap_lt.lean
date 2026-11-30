-- Prove2me | solution 1 for BN.sum_add_swap_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:56.848176+00:00
-- url     : https://prove2.me/submissions/e77be4f8-dc8e-43be-9c90-fac5b13b97ca

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution (f : Fin k → Fin k → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j =
      ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j), (f i j + f j i) := by
  have hunion (i : Fin k) :
      univ.erase i =
        univ.filter (fun j ↦ i < j) ∪ univ.filter (fun j ↦ j < i) := by
    ext j
    simp only [mem_erase, mem_union, mem_filter, mem_univ, and_true, true_and]
    rw [ne_comm]
    exact ne_iff_lt_or_gt
  have hdisj (i : Fin k) :
      Disjoint (univ.filter (fun j ↦ i < j)) (univ.filter (fun j ↦ j < i)) := by
    simp only [disjoint_left, mem_filter, mem_univ, true_and]
    intro j hij hji
    exact lt_asymm hij hji
  have hsplit (i : Fin k) :
      ∑ j, f i j =
        f i i + ∑ j ∈ univ.filter (fun j ↦ i < j), f i j +
          ∑ j ∈ univ.filter (fun j ↦ j < i), f i j := by
    have hi : i ∈ univ := mem_univ i
    rw [← sum_erase_add _ _ hi, hunion, sum_union (hdisj i)]
    ac_rfl
  simp_rw [hsplit, hf, zero_add]
  have hswap :
      ∑ i, ∑ j ∈ univ.filter (fun j ↦ j < i), f i j =
        ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j), f j i := by
    rw [sum_comm' (s := univ) (t := fun i ↦ univ.filter (fun j ↦ j < i))
      (t' := univ) (s' := fun j ↦ univ.filter (fun i ↦ j < i))
      (h := fun x y ↦ by simp [and_comm])]
  rw [sum_add_distrib, hswap, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
end BN
