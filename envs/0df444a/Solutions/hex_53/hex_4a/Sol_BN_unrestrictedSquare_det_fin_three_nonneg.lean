-- Prove2me | solution 1 for BN.unrestrictedSquare_det_fin_three_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:30:43.010127+00:00
-- url     : https://prove2.me/submissions/6069ba99-56c5-47e9-b8c4-6dc7578c77cb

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
import Theorems.hex_97.hex_46.Thm_BN_unrestrictedSquare_det_fin_three

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {a t : Fin 3 → ℝ}
    (ha : Monotone a) (ht : Monotone t) :
    0 ≤ (unrestrictedSquare a t).det := by
  rw [unrestrictedSquare_det_fin_three]
  have h01a : 0 ≤ a 1 - a 0 := sub_nonneg.mpr (ha (by decide : (0 : Fin 3) ≤ 1))
  have h12a : 0 ≤ a 2 - a 1 := sub_nonneg.mpr (ha (by decide : (1 : Fin 3) ≤ 2))
  have h02a : 0 ≤ a 2 - a 0 := sub_nonneg.mpr (ha (by decide : (0 : Fin 3) ≤ 2))
  have h01t : 0 ≤ t 1 - t 0 := sub_nonneg.mpr (ht (by decide : (0 : Fin 3) ≤ 1))
  have h12t : 0 ≤ t 2 - t 1 := sub_nonneg.mpr (ht (by decide : (1 : Fin 3) ≤ 2))
  have h02t : 0 ≤ t 2 - t 0 := sub_nonneg.mpr (ht (by decide : (0 : Fin 3) ≤ 2))
  positivity
end BN
