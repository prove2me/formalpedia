-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fineKnotVector_mono
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:29.398312+00:00
-- url     : https://prove2.me/submissions/df639088-0fb4-47bf-b8f6-39063a33bee7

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

theorem solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Monotone (fineKnotVector D x) := by
  have hmono_one : ∀ {a : Nat} [NeZero a] {f : Fin a → ℝ}, Monotone f → ∀ σ : ℝ,
      Monotone (insertKnot f σ) := by
    intro a _ f hf σ
    have hiff : ∀ i : Fin a, f i < σ ↔ (i : Nat) < insertPos f σ := by
      intro i
      constructor
      · intro hi
        have hsub : Finset.univ.filter (fun j : Fin a => (j : Nat) ≤ (i : Nat)) ⊆
            Finset.univ.filter (fun j : Fin a => f j < σ) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hf hj.2) hi⟩
        have hcard := Finset.card_le_card hsub
        have hcardL : (Finset.univ.filter (fun j : Fin a => (j : Nat) ≤ (i : Nat))).card = (i : Nat) + 1 := by
          have : Finset.univ.filter (fun j : Fin a => (j : Nat) ≤ (i : Nat)) = Finset.Iic i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
          rw [this, Fin.card_Iic]
        change _ ≤ insertPos f σ at hcard
        omega
      · intro hi
        by_contra hnot
        have hge : σ ≤ f i := le_of_not_gt hnot
        have hsub : Finset.univ.filter (fun j : Fin a => f j < σ) ⊆
            Finset.univ.filter (fun j : Fin a => (j : Nat) < (i : Nat)) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hji
          exact absurd (hj.2.trans_le hge) (not_lt.mpr (hf (Nat.le_of_not_lt hji)))
        have hcard := Finset.card_le_card hsub
        have hcardR : (Finset.univ.filter (fun j : Fin a => (j : Nat) < (i : Nat))).card = (i : Nat) := by
          have : Finset.univ.filter (fun j : Fin a => (j : Nat) < (i : Nat)) = Finset.Iio i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          rw [this, Fin.card_Iio]
        change insertPos f σ ≤ _ at hcard
        omega
    intro a1 b1 hab1
    unfold insertKnot
    split_ifs with hx1 hx2 hy1 hy2 hy1 hy2 hy1 hy2
    · exact hf hab1
    · exact le_of_lt ((hiff ⟨(a1 : Nat), lt_of_lt_of_le hx1 (insertPos_le f σ)⟩).mpr hx1)
    · exact hf (by show (a1 : Nat) ≤ (b1 : Nat) - 1; omega)
    · exfalso; omega
    · exact le_rfl
    · by_contra hlt
      have h1 := (hiff ⟨(b1 : Nat) - 1, by omega⟩).mp (not_le.mp hlt)
      dsimp at h1
      omega
    · exfalso; omega
    · exfalso; omega
    · exact hf (by show (a1 : Nat) - 1 ≤ (b1 : Nat) - 1; omega)
  have hmono_list : ∀ {a : Nat} [NeZero a] {f : Fin a → ℝ}, Monotone f →
      ∀ L : List ℝ, Monotone (insertList L f) := by
    intro a _ f hf L
    induction L generalizing a f with
    | nil =>
      intro x1 y1 hxy1
      exact hf hxy1
    | cons σ L' ih =>
      intro x1 y1 hxy1
      unfold insertList
      exact ih (hmono_one hf σ) (Fin.mk_le_mk.mpr hxy1)
  intro i j hij
  unfold fineKnotVector
  let inst : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  exact @hmono_list (4 * m - 2) inst D.openKnot D.openKnot_mono (sampleInsertions x) _ _
    (Fin.mk_le_mk.mpr hij)
