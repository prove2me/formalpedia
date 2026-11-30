-- Prove2me | solution 1 for BN.unrestricted_sq_two_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:14:06.038427+00:00
-- url     : https://prove2.me/submissions/320ed35f-45c2-44d4-88c7-84a714b44041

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
import Theorems.hex_b3.hex_df.Thm_BN_unrestricted_sq_two_eq

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {a b t u : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (htu : t ≤ u) :
    0 ≤ (t - a) ^ 2 * (u - b) ^ 2 - (u - a) ^ 2 * (t - b) ^ 2 := by
  rw [unrestricted_sq_two_eq]
  have hfac : 0 ≤ (t - u) * (a - b) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htu) (sub_nonpos.mpr hab)
  have hrest : 0 ≤ (t - a) * (u - b) + (u - a) * (t - b) := by nlinarith
  nlinarith
end BN
