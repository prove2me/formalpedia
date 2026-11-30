-- Prove2me | solution 1 for BN.stepCutoff_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:19:01.761427+00:00
-- url     : https://prove2.me/submissions/b954102b-603e-41cf-9761-26885b2fd09d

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
import Theorems.hex_50.hex_b3.Thm_BN_stepSupport_anti

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {n : ℕ} {a t : Fin n → ℝ} (ha : Monotone a) :
    Monotone (stepCutoff a t) := by
  intro i i' hii
  simp only [stepCutoff]
  by_cases hi' : (stepSupport a t i').Nonempty
  · have hi : (stepSupport a t i).Nonempty := hi'.mono (stepSupport_anti ha hii)
    simp only [hi, hi', ↓reduceDIte]
    exact (stepSupport a t i).min'_le _ ((stepSupport_anti ha hii) (min'_mem _ hi'))
  · simp only [hi', ↓reduceDIte]
    split_ifs <;> omega
end BN
