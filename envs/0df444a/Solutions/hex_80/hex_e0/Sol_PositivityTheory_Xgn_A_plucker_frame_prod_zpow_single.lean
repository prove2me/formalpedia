-- Prove2me | solution 1 for PositivityTheory.Xgn.A_plucker_frame.prod_zpow_single
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T12:19:25.496607+00:00
-- url     : https://prove2.me/submissions/450b638b-1be2-45c2-b4a3-b0a0b80a6bc2

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {Ω : Type} [Field Ω] {K : Type} [Fintype K] [DecidableEq K] (z : K → Ω)
    (p : K) : ∏ k, z k ^ (Pi.single p 1 : K → ℤ) k = z p := by
  rw [Finset.prod_eq_single p]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne, hk, Ne.symm hk]
  · simp
