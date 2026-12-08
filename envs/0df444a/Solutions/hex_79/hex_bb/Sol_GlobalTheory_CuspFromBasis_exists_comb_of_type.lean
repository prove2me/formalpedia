-- Prove2me | solution 1 for GlobalTheory.CuspFromBasis.exists_comb_of_type
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:24.206874+00:00
-- url     : https://prove2.me/submissions/cdf746a0-a171-464c-a469-fc5196b11d93

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

theorem solution {I : Type} {m : I → ℕ} {g : ℕ}
    (e : Fin g ≃ Σ τ : I, Fin (m τ)) (τ : I) {w : Fin g → ℂ}
    (hw : ∀ j, w j ≠ 0 → (e j).1 = τ) :
    ∃ cf : Fin (m τ) → ℂ,
      w = ∑ k, cf k • (Pi.single (e.symm ⟨τ, k⟩) 1 : Fin g → ℂ) := by
  classical
  refine ⟨fun k => w (e.symm ⟨τ, k⟩), ?_⟩
  ext j
  obtain ⟨⟨s, k⟩, rfl⟩ := e.symm.surjective j
  by_cases hst : s = τ
  · subst s
    simp [Finset.sum_apply, Pi.single_apply, e.symm.injective.eq_iff]
  · have hw0 : w (e.symm ⟨s, k⟩) = 0 := by
      by_contra h
      exact hst (by simpa using hw _ h)
    simp [Finset.sum_apply, e.symm.injective.eq_iff, hw0, hst]

#print axioms solution
