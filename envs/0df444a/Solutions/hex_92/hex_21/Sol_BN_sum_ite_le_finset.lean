-- Prove2me | solution 1 for BN.sum_ite_le_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:56.911916+00:00
-- url     : https://prove2.me/submissions/359ca0a0-eaa2-41e5-851f-3b17f2e7aafd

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
import Theorems.hex_b8.hex_a5.Thm_BN_sum_ite_le_real

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {n : ℕ} (s : Finset (Fin n)) :
    ∑ x ∈ s, ∑ y ∈ s, (if x ≤ y then (1 : ℝ) else 0) =
      (s.card : ℝ) * (s.card + 1) / 2 := by
  let e := s.orderEmbOfFin rfl
  have hs : map e.toEmbedding univ = s := map_orderEmbOfFin_univ s rfl
  rw [← hs, sum_map]
  refine (sum_congr rfl fun _ _ => sum_map _ _ _).trans ?_
  refine (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if_congr e.map_rel_iff rfl rfl).trans ?_
  rw [sum_ite_le_real s.card]
  simp [hs]
end BN
