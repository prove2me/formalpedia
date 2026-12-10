-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CIFlatPf.residueField_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:08:57.718776+00:00
-- url     : https://prove2.me/submissions/1e839bcb-ab48-4d98-97c6-c86baf9c83db

import Mathlib
set_option autoImplicit false
theorem solution (R : Type) [CommRing R] (p : Ideal R) [p.IsPrime] (x : p.ResidueField) :
    ∃ a : R, ∃ b : R, b ∉ p ∧ b • x = algebraMap R p.ResidueField a := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨⟨a, b⟩, hy⟩ := IsLocalization.surj p.primeCompl y
  refine ⟨a, b, b.2, ?_⟩
  show (b : R) • (IsLocalRing.residue _ y) = IsLocalRing.residue _ (algebraMap R (Localization.AtPrime p) a)
  rw [← hy]
  simp [Algebra.smul_def]
  rw [mul_comm]; rfl
