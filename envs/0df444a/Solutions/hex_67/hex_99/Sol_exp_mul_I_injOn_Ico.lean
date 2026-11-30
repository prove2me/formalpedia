-- Prove2me | solution 1 for exp_mul_I_injOn_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:24:43.959159+00:00
-- url     : https://prove2.me/submissions/66867369-98ea-4115-b273-1b11ef78c17c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution (c : ℝ) :
    InjOn (fun θ : ℝ => exp (θ * I)) (Ico c (c + 2 * Real.pi)) := by
  intro a ha b hb hab
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
  have him := congrArg Complex.im hm
  simp at him
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with h | h | h
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr h
    nlinarith [ha.1, hb.2]
  · subst h; simpa using him
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [ha.2, hb.1]
