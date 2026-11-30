-- Prove2me | solution 1 for BN.unrestrictedSquare_det_nonneg_chamber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:05.652688+00:00
-- url     : https://prove2.me/submissions/063636ee-beb5-4096-884a-8fafd0b12665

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
import Theorems.hex_58.hex_65.Thm_BN_unrestrictedSquare_submatrix_det_eq_zero
import Theorems.hex_ad.hex_6a.Thm_BN_unrestrictedSquare_det_two
import Theorems.hex_53.hex_4a.Thm_BN_unrestrictedSquare_det_fin_three_nonneg
import Theorems.hex_78.hex_dd.Thm_BN_unrestrictedSquare_det_one

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {n : ℕ} {a t : Fin n → ℝ}
    (ha : Monotone a) (ht : Monotone t)
    (hch : n = 0 ∨ ∃ _ : NeZero n, a (finLast n) ≤ t 0) :
    0 ≤ (unrestrictedSquare a t).det := by
  rcases n with _ | n
  · simp [det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  have hlast : a (finLast (n + 1)) ≤ t 0 := by
    rcases hch with h | ⟨_, h⟩
    · cases h
    · exact h
  rcases n with _ | n
  · exact unrestrictedSquare_det_one
  rcases n with _ | n
  · exact unrestrictedSquare_det_two (ha (Fin.zero_le 1)) (ht (Fin.zero_le 1)) hlast
  rcases n with _ | n
  · exact unrestrictedSquare_det_fin_three_nonneg ha ht
  · exact (unrestrictedSquare_submatrix_det_eq_zero (by omega : 4 ≤ n + 4) a t id id).symm.le
end BN
