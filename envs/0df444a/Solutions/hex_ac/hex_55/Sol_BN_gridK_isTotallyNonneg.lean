-- Prove2me | solution 1 for BN.gridK_isTotallyNonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:02:52.5709+00:00
-- url     : https://prove2.me/submissions/17a1b673-9c6a-43ac-b940-360bf9f84058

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
import Theorems.hex_64.hex_c2.Thm_BN_stepKernel_isTotallyNonneg
import Theorems.hex_ab.hex_3b.Thm_BN_diagonal_isTotallyNonneg
import Theorems.hex_2d.hex_92.Thm_BN_IsTotallyNonneg_mul
import Theorems.hex_1c.hex_6f.Thm_BN_gridDelta_nonneg
import Theorems.hex_06.hex_58.Thm_BN_gridPt_mono
import Theorems.hex_1b.hex_78.Thm_BN_gridH2_isTotallyNonneg

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r)
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t) (N : ℕ) :
    IsTotallyNonneg (gridK hr a t N) :=
  ((((stepKernel_isTotallyNonneg ha (gridPt_mono hr a t N)).mul
        (diagonal_isTotallyNonneg _ fun _ => gridDelta_nonneg hr a t N)).mul
      (gridH2_isTotallyNonneg N)).mul
    (diagonal_isTotallyNonneg _ fun _ => gridDelta_nonneg hr a t N)).mul
    (stepKernel_isTotallyNonneg (gridPt_mono hr a t N) ht)
end BN
