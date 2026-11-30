-- Prove2me | solution 1 for ColomboGeneralK2.Odd.aCoeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:49.022168+00:00
-- url     : https://prove2.me/submissions/f7a93115-1e92-4a82-89a6-ef53c734d9f6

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
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (hbound : i + k + 2 ≤ n) : 0 ≤ aCoeff K τ i k := by
  unfold aCoeff
  dsimp only
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hip : i < insertPos K τ := not_le.mp h2
    have hi_lt : K ⟨i, by omega⟩ < τ := by
      by_contra hnot
      have hge : τ ≤ K ⟨i, by omega⟩ := le_of_not_gt hnot
      have hsub : Finset.univ.filter (fun j : Fin n => K j < τ) ⊆ Finset.Iio ⟨i, by omega⟩ := by
        intro j hj
        rw [Finset.mem_Iio, Fin.lt_def]
        have hjlt : K j < τ := (Finset.mem_filter.mp hj).2
        by_contra hji
        dsimp at hji
        exact absurd (hjlt.trans_le hge) (not_lt.mpr (hK (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hji))))
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      change insertPos K τ ≤ _ at hcard
      dsimp at hcard
      omega
    rw [show knotAt K i = K ⟨i, by omega⟩ from dif_pos (by omega)]
    refine div_nonneg (sub_nonneg.mpr (le_of_lt hi_lt)) (sub_nonneg.mpr ?_)
    rw [show knotAt (insertKnot K τ) (i + k + 1) =
        insertKnot K τ ⟨i + k + 1, by omega⟩ from dif_pos (by omega)]
    unfold insertKnot
    split_ifs with ha1 ha2
    · exact absurd ha1 h1
    · exact le_of_lt hi_lt
    · exact hK (Fin.mk_le_mk.mpr (by dsimp; omega))
