-- Prove2me | solution 1 for GlobalTheory.LatAlgebraic.natAbs_discr_of_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:12:55.856431+00:00
-- url     : https://prove2.me/submissions/80184032-a0af-40f3-a8ed-0964c70162b1

import Mathlib

open NumberField

theorem solution (F : Type) [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    (discr F).natAbs = 1 := by
  have hbt : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h
  have hsurj : Function.Surjective (algebraMap ℚ F) := by
    intro x
    have hx : x ∈ (⊥ : Subalgebra ℚ F) := by rw [hbt]; trivial
    exact Algebra.mem_bot.mp hx
  let e : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofBijective (Algebra.ofId ℚ F) ⟨(algebraMap ℚ F).injective, hsurj⟩
  have := NumberField.discr_eq_discr_of_algEquiv ℚ e
  rw [← this, NumberField.discr_rat]
  rfl
