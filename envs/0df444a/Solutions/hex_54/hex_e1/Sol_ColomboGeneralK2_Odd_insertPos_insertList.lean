-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_insertList
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:31.126359+00:00
-- url     : https://prove2.me/submissions/181c7b0f-dbfc-46cc-96ae-72aa0641545c

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (L : List ℝ) (τ : ℝ) :
    insertPos (insertList L K) τ = insertPos K τ + (L.filter (fun σ => σ < τ)).length := by
  have _ := hK
  have hpos_cast : ∀ {a b : Nat} [NeZero a] [NeZero b] (f : Fin b → ℝ) (h : a = b),
      insertPos (fun i : Fin a => f ⟨(i : Nat), by omega⟩) τ = insertPos f τ := by
    intro a b _ _ f h; subst h; rfl
  have hpos_one : ∀ {a : Nat} [NeZero a] (f : Fin a → ℝ) (σ : ℝ),
      insertPos (insertKnot f σ) τ = insertPos f τ + (if σ < τ then 1 else 0) := by
    intro a _ f σ
    let p : Fin (a + 1) := ⟨insertPos f σ, Nat.lt_succ_of_le (insertPos_le f σ)⟩
    have hp : insertKnot f σ p = σ := by
      unfold insertKnot
      rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl]
    have hsucc : ∀ j : Fin a, insertKnot f σ (p.succAbove j) = f j := by
      intro j
      unfold Fin.succAbove insertKnot
      by_cases hj : j.castSucc < p
      · have hjval : (j : Nat) < insertPos f σ := hj
        rw [if_pos hj, dif_pos (by simpa using hjval)]
        rfl
      · rw [if_neg hj]
        have hjge : insertPos f σ ≤ (j : Nat) := not_lt.mp hj
        have h1 : ¬ (j.succ : Nat) < insertPos f σ := by
          change ¬ (j : Nat) + 1 < insertPos f σ; omega
        have h2 : (j.succ : Nat) ≠ insertPos f σ := by
          change (j : Nat) + 1 ≠ insertPos f σ; omega
        rw [dif_neg h1, dif_neg h2]
        exact congrArg f (Fin.ext (by simp))
    unfold insertPos
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ p]
    simp only [hp, hsucc]
    rw [Nat.add_comm]
  have hmain : ∀ (L : List ℝ) {a : Nat} [NeZero a] (f : Fin a → ℝ),
      insertPos (insertList L f) τ = insertPos f τ + (L.filter (fun σ => σ < τ)).length := by
    intro L
    induction L with
    | nil =>
      intro a _ f
      unfold insertList
      rw [hpos_cast f (by simp)]
      simp
    | cons σ L' ih =>
      intro a _ f
      unfold insertList
      rw [hpos_cast (insertList L' (insertKnot f σ)) (by simp; omega),
        ih (insertKnot f σ), hpos_one f σ]
      by_cases hστ : σ < τ
      · simp only [List.filter_cons, hστ, decide_true, List.length_cons, if_true]
        omega
      · simp only [List.filter_cons, decide_eq_true_eq, hστ, ↓reduceIte]
        omega
  exact hmain L K
