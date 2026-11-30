-- Prove2me | solution 1 for BN.unrestrictedSquare_submatrix_det_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:39.64755+00:00
-- url     : https://prove2.me/submissions/9b0a9cc0-dece-4fee-a92c-442ffcbb3311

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
import Theorems.hex_ae.hex_1c.Thm_BN_unrestrictedSquare_submatrix_eq_mul

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {r : ℕ} (hr : 4 ≤ r)
    (a : ι → ℝ) (t : κ → ℝ) (I : Fin r → ι) (J : Fin r → κ) :
    ((unrestrictedSquare a t).submatrix I J).det = 0 := by
  rw [unrestrictedSquare_submatrix_eq_mul]
  set P := (unrestrictedSquareLeft a).submatrix I (id : Fin 3 → Fin 3)
  set Q := (unrestrictedSquareRight t).submatrix (id : Fin 3 → Fin 3) J
  have hrank : (P * Q).rank ≤ 3 :=
    (rank_mul_le_left P Q).trans <|
      (rank_le_card_width P).trans_eq (Fintype.card_fin 3)
  by_contra hdet
  have hunit : IsUnit (P * Q) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hcard : (P * Q).rank = r := by
    simpa using rank_of_isUnit (P * Q) hunit
  omega
end BN
