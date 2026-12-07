-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clock_kernel_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:27:54.735946+00:00
-- url     : https://prove2.me/submissions/bd607998-9c3b-4bb9-ac84-0c3394e439aa

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution (q : Time) :
    (∀ a b : Mass, expNegMass q (a+b) = expNegMass q a * expNegMass q b) ∧
      Antitone (expNegMass q) ∧ (∀ a : Mass, expNegMass q a ≤ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    by_cases ha : a = ⊤
    · simp [ha,expNegMass]
    by_cases hb : b = ⊤
    · simp [hb,expNegMass]
    have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
    simp only [expNegMass,ha,hb,hab,if_false,ENNReal.toReal_add ha hb]
    rw [mul_add,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  · intro a b hab
    by_cases hb : b = ⊤
    · simp [hb,expNegMass]
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    simp only [expNegMass,ha,hb,if_false]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb hab) q.coe_nonneg)))
  · intro a
    by_cases ha : a = ⊤
    · simp [ha,expNegMass]
    simp only [expNegMass,ha,if_false]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)))
