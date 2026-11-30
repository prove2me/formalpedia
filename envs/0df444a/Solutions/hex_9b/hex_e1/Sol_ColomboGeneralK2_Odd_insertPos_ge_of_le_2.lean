-- Prove2me | solution 2 for ColomboGeneralK2.Odd.insertPos_ge_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:18.240416+00:00
-- url     : https://prove2.me/submissions/8b428e1a-5d82-4818-9112-4b397831608c

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_21.hex_3e.Thm_ColomboGeneralK2_Odd_insertPos_lt_iff

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {i : Fin n} (hi : insertPos K τ ≤ (i : Nat)) : τ ≤ K i := by
  by_contra hnot
  have hlt : K i < τ := lt_of_not_ge hnot
  have hii := (insertPos_lt_iff hK τ i).mp hlt
  omega
end ColomboGeneralK2.Odd
