-- Prove2me | solution 1 for BN.sum_ite_le_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:31.917144+00:00
-- url     : https://prove2.me/submissions/372d4b31-803b-41c1-b8cf-43f54feb2da8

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

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then (1 : ℝ) else 0) =
      (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [@Fin.sum_univ_succ ℝ _ n]
    have h0 : ∑ j : Fin (n + 1), (if (0 : Fin (n + 1)) ≤ j then (1 : ℝ) else 0) =
        (n + 1 : ℝ) := by
      simp [Fin.zero_le]
    have hrest :
        ∑ i : Fin n, ∑ j : Fin (n + 1), (if i.succ ≤ j then (1 : ℝ) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if i ≤ j then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [@Fin.sum_univ_succ ℝ _ n]
      have : ¬ i.succ ≤ (0 : Fin (n + 1)) :=
        not_le.mpr (Fin.succ_pos i)
      simp [this, Fin.succ_le_succ_iff]
    rw [h0, hrest, ih]
    push_cast
    ring
end BN
