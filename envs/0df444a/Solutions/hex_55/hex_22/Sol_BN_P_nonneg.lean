-- Prove2me | solution 1 for BN.P_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:36.835426+00:00
-- url     : https://prove2.me/submissions/c19f1846-6479-4e00-a199-63c0886366c7

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_4b.hex_19.Thm_BN_P_expand
import Theorems.hex_6d.hex_2a.Thm_BN_sq_sub_truncSq_nonneg
import Theorems.hex_27.hex_f7.Thm_BN_truncSq_sub_truncSq_nonneg
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos


set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P t q x := by
  rw [P_expand]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (a0_pos t q hq).le hx
  · exact sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hq i).le (ht i).le) (sq_sub_truncSq_nonneg hx (ht i))
  · refine sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    have htij : t i ≤ t j := hmono hij.le
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hq i).le (hq j).le) (sub_nonneg.mpr htij))
      (truncSq_sub_truncSq_nonneg hx (ht i) htij)
end BN
