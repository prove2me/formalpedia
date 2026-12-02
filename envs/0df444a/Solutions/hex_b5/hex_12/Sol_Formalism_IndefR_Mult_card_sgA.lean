-- Prove2me | solution 1 for Formalism.IndefR.Mult.card_sgA
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:18:25.53115+00:00
-- url     : https://prove2.me/submissions/39f89273-feb7-4660-9fcc-b789236cf85a

import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
theorem aux_count_sg (q j : ℕ) :
    ((Finset.range (q + 2 * j)).filter (fun a => decide (a < q ∨ Even (a - q)) = true)).card = q + j := by
  induction j with
  | zero =>
    simp only [mul_zero, add_zero]
    rw [Finset.filter_true_of_mem]
    · simp
    · intro a ha
      have := Finset.mem_range.mp ha
      simp [this]
  | succ j ih =>
    have e : q + 2 * (j + 1) = (q + 2 * j + 1) + 1 := by ring
    rw [e, Finset.range_add_one, Finset.filter_insert, Finset.range_add_one, Finset.filter_insert]
    have h1 : ¬ (q + 2 * j + 1 < q ∨ Even (q + 2 * j + 1 - q)) := by
      have : q + 2 * j + 1 - q = 2 * j + 1 := by omega
      refine not_or.mpr ⟨by omega, ?_⟩
      rw [this]
      simp [Nat.even_add_one]
    have h2 : (q + 2 * j < q ∨ Even (q + 2 * j - q)) := by
      right
      have : q + 2 * j - q = 2 * j := by omega
      rw [this]; exact even_two_mul j
    simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
    rw [Finset.card_insert_of_notMem (by simp), ih]
    ring

theorem aux_count_sg2 (q j : ℕ) :
    ((Finset.range (q + 2 * j + 1)).filter (fun a => decide (a < q ∨ Even (a - q)) = true)).card = q + j + 1 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have h2 : (q + 2 * j < q ∨ Even (q + 2 * j - q)) := by
    right
    have : q + 2 * j - q = 2 * j := by omega
    rw [this]; exact even_two_mul j
  simp only [h2, decide_true, if_true]
  rw [Finset.card_insert_of_notMem (by simp), aux_count_sg]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem _root_.solution (R : Ranks) :
    (Finset.univ.filter fun a : Fin R.r => sgA R a = true).card = R.k - 1 + R.m / 2  := by
  classical
  have hr : R.r = R.k + R.m - 1 := rfl
  have conv : (Finset.univ.filter fun a : Fin R.r => sgA R a = true).card
      = ((Finset.range R.r).filter (fun a => decide (a < R.k - 1 ∨ Even (a - (R.k - 1))) = true)).card := by
    rw [Finset.card_filter (fun a : Fin R.r => sgA R a = true) Finset.univ, Finset.card_filter]
    simp only [sgA]
    exact Fin.sum_univ_eq_sum_range (fun a => if decide (a < R.k - 1 ∨ Even (a - (R.k - 1))) = true then 1 else 0) R.r
  rw [conv]
  obtain ⟨j, hj⟩ := R.m_even
  by_cases hk : R.k = 0
  · rcases j with _ | j'
    · have h0 : R.r = 0 := by rw [hr]; omega
      rw [h0]; simp [hk, hj]
    · have h0 : R.r = 0 + 2 * j' + 1 := by rw [hr]; omega
      have h3 := aux_count_sg2 0 j'
      rw [h0, hk]
      simp only [Nat.zero_sub, Nat.sub_zero] at h3 ⊢
      rw [h3]; omega
  · have h0 : R.r = (R.k - 1) + 2 * j := by rw [hr]; omega
    rw [h0]
    rw [aux_count_sg (R.k - 1) j]
    omega

