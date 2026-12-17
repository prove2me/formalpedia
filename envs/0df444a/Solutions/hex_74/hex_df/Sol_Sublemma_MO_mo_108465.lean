-- Prove2me | solution 1 for Sublemma.MO.mo_108465
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:46.456434+00:00
-- url     : https://prove2.me/submissions/ca6e6f23-afeb-442b-b2ee-3201e2160e6b

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L],
    (∀ F : IntermediateField K L, IntermediateField.fixedField F.fixingSubgroup = F) ∧
    (∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) := by
  intro K L _ _ _ _ _
  exact ⟨fun F => IsGalois.fixedField_fixingSubgroup F,
    fun H => IntermediateField.fixingSubgroup_fixedField H⟩
