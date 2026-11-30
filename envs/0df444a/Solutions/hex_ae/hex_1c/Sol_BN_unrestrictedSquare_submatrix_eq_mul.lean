-- Prove2me | solution 1 for BN.unrestrictedSquare_submatrix_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:04:04.258798+00:00
-- url     : https://prove2.me/submissions/1bf8bb1d-fba7-4c93-8c5b-165d841ea95e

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
theorem _root_.solution (a : ι → ℝ) (t : κ → ℝ)
    {r c : Type*} (I : r → ι) (J : c → κ) :
    (unrestrictedSquare a t).submatrix I J =
      (unrestrictedSquareLeft a).submatrix I id *
        (unrestrictedSquareRight t).submatrix id J := by
  rw [unrestrictedSquare_eq_mul]
  exact submatrix_mul _ _ I id J Function.bijective_id
end BN
