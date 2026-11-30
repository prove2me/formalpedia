-- Prove2me | solution 1 for BN.unrestrictedSquare_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:09:34.16128+00:00
-- url     : https://prove2.me/submissions/a33c2af3-0f80-4bdc-93c4-75a5de6585f4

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
import Theorems.hex_5c.hex_ed.Thm_BN_unrestrictedSquare_eq_mul

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution [Fintype κ] (a : ι → ℝ) (t : κ → ℝ) :
    (unrestrictedSquare a t).rank ≤ 3 := by
  rw [unrestrictedSquare_eq_mul]
  refine (rank_mul_le_left (unrestrictedSquareLeft a) _).trans ?_
  exact (rank_le_card_width (unrestrictedSquareLeft a)).trans_eq (Fintype.card_fin 3)
end BN
