-- Prove2me | solution 1 for AffBraidLang.affhecke_v1_specialization
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:31:16.568117+00:00
-- url     : https://prove2.me/submissions/a5b4d037-054c-48fd-b6c6-6d98b920ffed

import Definitions.hex_69.hex_63.Def_AffBraidLang_special

open AffBraidLang

theorem solution (n : ℕ) [NeZero n] :
    ∃ F : AffHecke n →+* MonoidAlgebra ℤ (AffWeyl n),
      Function.Surjective F ∧
      ∀ i : Fin n, F (T n i) = MonoidAlgebra.of ℤ (AffWeyl n) (genW n i) := by
  refine ⟨Ideal.Quotient.lift (affHeckeIdeal n) (specHom' n) (specHom'_mem_ideal n), ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := specHom'_surjective n y
    exact ⟨Ideal.Quotient.mk (affHeckeIdeal n) x, by rw [Ideal.Quotient.lift_mk]; exact hx⟩
  · intro i
    rw [T, Ideal.Quotient.lift_mk, specHom'_of]

