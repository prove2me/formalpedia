-- Prove2me | solution 1 for BN.truncatedSquare_eq_unrestrictedSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:38:49.525133+00:00
-- url     : https://prove2.me/submissions/ff35964a-1437-48dd-ad84-b876bf7bdfa5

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
import Theorems.hex_f4.hex_58.Thm_BN_truncatedSquare_eq_unrestricted_of_le
import Theorems.hex_f6.hex_e6.Thm_BN_le_finLast

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {k : ℕ} [NeZero k] {a t : Fin k → ℝ}
    (ha : Monotone a) (ht : Monotone t) (h : a (finLast k) ≤ t 0) :
    truncatedSquare a t = unrestrictedSquare a t := by
  ext i j
  refine truncatedSquare_eq_unrestricted_of_le ?_
  exact (ha (le_finLast i)).trans (h.trans (ht (Fin.zero_le j)))
end BN
