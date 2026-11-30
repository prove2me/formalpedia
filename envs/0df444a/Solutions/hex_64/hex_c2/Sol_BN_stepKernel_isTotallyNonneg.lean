-- Prove2me | solution 1 for BN.stepKernel_isTotallyNonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:26.140837+00:00
-- url     : https://prove2.me/submissions/4ced72b6-c53e-48a1-81b9-5c29d56fcc21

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
import Theorems.hex_9f.hex_5f.Thm_BN_stepKernel_submatrix_eq
import Theorems.hex_35.hex_7d.Thm_BN_stepKernel_det_nonneg

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} {a : Fin r → ℝ} {t : Fin c → ℝ}
    (ha : Monotone a) (ht : Monotone t) :
    IsTotallyNonneg (stepKernel a t) := by
  intro k I J hI hJ
  rw [stepKernel_submatrix_eq]
  exact stepKernel_det_nonneg (ha.comp hI.monotone) (ht.comp hJ.monotone)
end BN
