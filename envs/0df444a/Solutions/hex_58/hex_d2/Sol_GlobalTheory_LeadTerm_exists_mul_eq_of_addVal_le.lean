-- Prove2me | solution 1 for GlobalTheory.LeadTerm.exists_mul_eq_of_addVal_le
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:03:26.139153+00:00
-- url     : https://prove2.me/submissions/09397267-daf4-4471-8ebe-277f652e9db5

import Mathlib

theorem solution {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime P)] (x y : R)
    (h : IsDiscreteValuationRing.addVal (Localization.AtPrime P) (algebraMap R _ y) ≤
      IsDiscreteValuationRing.addVal (Localization.AtPrime P) (algebraMap R _ x)) :
    ∃ s ∉ P, ∃ a : R, s * x = a * y := by
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp h
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl z
  refine ⟨s, s.property, a, ?_⟩
  apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  simp only [map_mul]
  rw [hz, mul_comm (algebraMap R _ (s : R)), mul_assoc, hs, mul_comm]
