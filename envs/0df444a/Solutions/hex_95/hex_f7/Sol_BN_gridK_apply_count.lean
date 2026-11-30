-- Prove2me | solution 1 for BN.gridK_apply_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:36:47.067365+00:00
-- url     : https://prove2.me/submissions/06ec6624-a2d7-4c5b-8390-566fddf21058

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
import Theorems.hex_dc.hex_ec.Thm_BN_gridK_apply
import Theorems.hex_92.hex_21.Thm_BN_sum_ite_le_finset
import Theorems.hex_cf.hex_db.Thm_BN_grid_pair_sum_eq

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) (i : Fin r) (j : Fin c) :
    gridK hr a t N i j =
      gridDelta hr a t N ^ 2 *
        ((gridSupport hr a t N i j).card : ℝ) *
          (((gridSupport hr a t N i j).card : ℝ) + 1) / 2 := by
  rw [gridK_apply, grid_pair_sum_eq]
  have hswap :
      ∑ ℓ ∈ gridSupport hr a t N i j, ∑ k ∈ gridSupport hr a t N i j,
          (if k ≤ ℓ then (1 : ℝ) else 0) =
        ∑ k ∈ gridSupport hr a t N i j, ∑ ℓ ∈ gridSupport hr a t N i j,
          (if k ≤ ℓ then (1 : ℝ) else 0) :=
    Finset.sum_comm
  rw [hswap, sum_ite_le_finset]
  ring
end BN
