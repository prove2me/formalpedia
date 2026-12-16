-- Prove2me | solution 1 for Sublemma.MO.mo_96347_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:35.450491+00:00
-- url     : https://prove2.me/submissions/a10a80df-e3dc-4c85-b366-952b6373be3e

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_37.hex_75.Def_Sublemma_Defs_mo_96347

set_option autoImplicit false

open Sublemma.Defs.mo_96347

private theorem sm (a : ℝ) (l : List ℝ) : (l.map (a*·)).sum = a*l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]
private theorem ea (l k : List ℝ) : entropy (l ++ k) = entropy l + entropy k := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]
private theorem entropy_map_scale (a : ℝ) (ha : a ≠ 0) (l : List ℝ) : entropy (l.map (a*·)) = a*entropy l - a*Real.log a*l.sum := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [hx, entropy, ih]
    · simp [entropy, ih, Real.log_mul ha hx]; ring

theorem solution : ∀ (p : ℝ) (_hp : 0 < p) (_hp' : p < 1),
    ∀ n : ℕ, (weights p n).sum=1 ∧ entropy (weights p n)=
      (n:ℝ)*(-(p*Real.log p+(1-p)*Real.log (1-p))) := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    have h : 1-p ≠ 0 := by linarith
    constructor
    · simp [weights, List.sum_append, sm, ih.1]
    · simp only [weights, ea, entropy_map_scale _ h, entropy_map_scale _ hp.ne', ih.1, ih.2, Nat.cast_succ]; ring
