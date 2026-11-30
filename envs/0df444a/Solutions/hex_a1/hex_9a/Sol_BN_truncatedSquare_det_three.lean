-- Prove2me | solution 1 for BN.truncatedSquare_det_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:31:17.532128+00:00
-- url     : https://prove2.me/submissions/ebfed4fa-6607-4198-9f9a-895cfcd7399f

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_53.hex_4a.Thm_BN_unrestrictedSquare_det_fin_three_nonneg
import Theorems.hex_61.hex_9f.Thm_BN_truncated_sq_two_nonneg
import Theorems.hex_ee.hex_91.Thm_BN_truncatedSquare_eq_zero_of_le
import Theorems.hex_8d.hex_4f.Thm_BN_truncatedSquare_eq_unrestrictedSquare
import Theorems.hex_35.hex_86.Thm_BN_truncatedSquare_det_eq_zero_of_le_first
import Theorems.hex_f5.hex_54.Thm_BN_truncatedSquare_det_three_mixed

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {a t : Fin 3 → ℝ} (ha : Monotone a) (ht : Monotone t) :
    0 ≤ (truncatedSquare a t).det := by
  have h01a : a 0 ≤ a 1 := ha (by decide : (0 : Fin 3) ≤ 1)
  have h12a : a 1 ≤ a 2 := ha (by decide : (1 : Fin 3) ≤ 2)
  have h02a : a 0 ≤ a 2 := ha (by decide : (0 : Fin 3) ≤ 2)
  have h01t : t 0 ≤ t 1 := ht (by decide : (0 : Fin 3) ≤ 1)
  have h12t : t 1 ≤ t 2 := ht (by decide : (1 : Fin 3) ≤ 2)
  have h02t : t 0 ≤ t 2 := ht (by decide : (0 : Fin 3) ≤ 2)
  rcases le_or_gt (t 0) (a 0) with ht0 | h0t
  · exact (truncatedSquare_det_eq_zero_of_le_first ha ht0).symm.le
  rcases le_or_gt (a 2) (t 0) with ha2 | ht0a2
  · rw [truncatedSquare_eq_unrestrictedSquare ha ht ha2]
    exact unrestrictedSquare_det_fin_three_nonneg ha ht
  -- a 0 < t 0 < a 2, so s = 1 or s = 2
  rcases le_or_gt (a 1) (t 0) with h1t | ht01a
  · -- s = 2: a 0 ≤ a 1 ≤ t 0 < a 2
    rcases le_or_gt (t 1) (a 2) with ht1a2 | ha2t1
    · -- p ≥ 2: columns 0,1 vanish on the last row, and col 0,1 have support in 2 rows
      -- t 1 ≤ a 2, so j0 ≥ 1, p ≥ 2 = s. If t 1 < a 2 then p > 2 or p = 2 with extra zeros.
      have h20 : truncatedSquare a t 2 0 = 0 := by
        simpa [truncatedSquare] using truncatedSquare_eq_zero_of_le ht0a2.le
      have h21 : truncatedSquare a t 2 1 = 0 := by
        simpa [truncatedSquare] using truncatedSquare_eq_zero_of_le ht1a2
      -- last row is [0, 0, *]; if also t 2 ≤ a 2 the row is 0
      rcases le_or_gt (t 2) (a 2) with ht2a2 | ha2t2
      · exact (det_eq_zero_of_row_eq_zero (2 : Fin 3) (by
          intro j
          fin_cases j
          · exact h20
          · exact h21
          · simpa [truncatedSquare] using truncatedSquare_eq_zero_of_le ht2a2)).symm.le
      · -- last row [0, 0, *]; det = A22 * (A00 A11 - A01 A10)
        have hdet :
            (truncatedSquare a t).det =
              truncatedSquare a t 2 2 *
                (truncatedSquare a t 0 0 * truncatedSquare a t 1 1 -
                  truncatedSquare a t 0 1 * truncatedSquare a t 1 0) := by
          rw [det_fin_three]
          simp only [h20, h21, mul_zero, add_zero, sub_zero]
          ring
        rw [hdet]
        exact mul_nonneg (sq_nonneg _) (truncated_sq_two_nonneg h01a h01t)
    · exact truncatedSquare_det_three_mixed h01a h1t ht0a2.le ha2t1.le h01t h12t
  · -- s = 1: a 0 < t 0 < a 1 ≤ a 2, column 0 vanishes on rows 1,2
    have h10 : truncatedSquare a t 1 0 = 0 :=
      truncatedSquare_eq_zero_of_le ht01a.le
    have h20 : truncatedSquare a t 2 0 = 0 :=
      truncatedSquare_eq_zero_of_le (ht01a.le.trans h12a)
    have hdet :
        (truncatedSquare a t).det =
          truncatedSquare a t 0 0 *
            (truncatedSquare a t 1 1 * truncatedSquare a t 2 2 -
              truncatedSquare a t 1 2 * truncatedSquare a t 2 1) := by
      rw [det_fin_three]
      simp only [h10, h20, mul_zero, zero_mul, add_zero, sub_zero]
      ring
    rw [hdet]
    exact mul_nonneg (sq_nonneg _) (truncated_sq_two_nonneg h12a h12t)
end BN
