-- Prove2me | solution 1 for BN.sq_sub_truncSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:25:51.211+00:00
-- url     : https://prove2.me/submissions/91fabd3a-3d2a-4dcf-9e08-83d586c8399a

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_cc.hex_42.Thm_BN_truncSq_eq_zero
import Theorems.hex_10.hex_0e.Thm_BN_truncSq_eq_sq

set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution {ti x : ℝ} (hx : 0 ≤ x) (hti : 0 < ti) :
    0 ≤ x ^ 2 - truncSq ti x := by
  rcases le_total x ti with hxt | htx
  · rw [truncSq_eq_zero hxt, sub_zero]
    exact sq_nonneg x
  · rw [truncSq_eq_sq htx, sq_sub_sq]
    have hdiff : x - (x - ti) = ti := by ring
    have hsum : x + (x - ti) = 2 * x - ti := by ring
    rw [hdiff, hsum]
    have h2x : ti ≤ 2 * x := by
      calc
        ti ≤ x := htx
        _ ≤ x + x := le_add_of_nonneg_left hx
        _ = 2 * x := (two_mul x).symm
    exact mul_nonneg (sub_nonneg.mpr h2x) hti.le
end BN
