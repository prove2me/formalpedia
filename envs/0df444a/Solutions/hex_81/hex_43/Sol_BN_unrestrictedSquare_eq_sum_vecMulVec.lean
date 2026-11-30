-- Prove2me | solution 1 for BN.unrestrictedSquare_eq_sum_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:30.787046+00:00
-- url     : https://prove2.me/submissions/e900b215-2488-4859-9a3b-669929605da1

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
namespace BN
theorem _root_.solution (a : ι → ℝ) (t : κ → ℝ) :
    unrestrictedSquare a t =
      vecMulVec (fun i => a i ^ 2) (fun _ => (1 : ℝ)) +
      vecMulVec (fun _ => (1 : ℝ)) (fun j => t j ^ 2) +
      (-2 : ℝ) • vecMulVec a t := by
  ext i j
  simp [vecMulVec_apply]
  ring
end BN
