-- Prove2me | solution 1 for GlobalTheory.TupRoot.finite_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:22:30.32389+00:00
-- url     : https://prove2.me/submissions/d3c0605b-3485-496c-b148-51db5442f879

import Mathlib
set_option autoImplicit false
open scoped Classical
theorem solution (n : ℕ) (hn : 0 < n) : {z : Circle | z ^ n = 1}.Finite := by
  have h : {z : Circle | z ^ n = 1} ⊆ (fun u : Circle => (u : ℂ)) ⁻¹' {z : ℂ | z ^ n = 1} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    have := congrArg (fun u : Circle => (u : ℂ)) hz
    simpa using this
  have hf : ({z : ℂ | z ^ n = 1}).Finite := by
    have : {z : ℂ | z ^ n = 1} = ((Polynomial.nthRoots n (1:ℂ)).toFinset : Set ℂ) := by
      ext z; simp [Polynomial.mem_nthRoots hn]
    rw [this]; exact Finset.finite_toSet _
  exact (hf.preimage Circle.coe_injective.injOn).subset h
