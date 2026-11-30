-- Prove2me | solution 1 for e0_apply
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:20.075128+00:00
-- url     : https://prove2.me/submissions/6fba2cba-3009-4203-ae76-13ac4c23307e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem solution (n : ℕ) : e0 n = if n = 0 then 1 else 0 := by
  simp [e0, lp.single_apply, Pi.single_apply]
