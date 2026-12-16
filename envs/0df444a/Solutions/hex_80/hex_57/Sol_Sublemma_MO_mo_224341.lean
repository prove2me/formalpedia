-- Prove2me | solution 1 for Sublemma.MO.mo_224341
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:34.923966+00:00
-- url     : https://prove2.me/submissions/0a0134e2-2367-4aee-82e5-4002be8551d3

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e4.hex_a9.Def_Sublemma_Defs_mo_224341

set_option autoImplicit false

open Sublemma.Defs.mo_224341
open Problem

theorem solution : ∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2) := by
  intro a b
  have hf : ∀ v : Bool × Bool, Problem.form a b v =
      2*b*Problem.sign v.1*Problem.sign v.2 := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp only [Problem.form, Problem.sign] <;> norm_num <;> ring
  unfold Problem.count
  simp only [hf]
  rcases lt_trichotomy b 0 with h | h | h
  · have e : Finset.univ.filter (fun v : Bool × Bool =>
        0 ≤ 2*b*Problem.sign v.1*Problem.sign v.2) = {(true, false), (false, true)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> simp [Problem.sign] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
  · subst h
    simp
  · have e : Finset.univ.filter (fun v : Bool × Bool =>
        0 ≤ 2*b*Problem.sign v.1*Problem.sign v.2) = {(true, true), (false, false)} := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> simp [Problem.sign] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
