-- Prove2me | solution 1 for Kyprianou.Ch06.competingClockUpperRectangleMeasureExt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T12:13:15.582928+00:00
-- url     : https://prove2.me/submissions/40ed0c78-6bfc-4cb1-b627-8bb14fc335bf

import Mathlib
open MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (mu nu : Measure (WithTop NNReal × WithTop NNReal))
    [IsFiniteMeasure mu]
    (h : ∀ S T : Set (WithTop NNReal),
      (S = univ ∨ ∃ s : WithTop NNReal, S = Ioi s) →
      (T = univ ∨ ∃ t : WithTop NNReal, T = Ioi t) →
      mu (S ×ˢ T) = nu (S ×ˢ T)) :
    mu = nu := by
  let C : Set (Set (WithTop NNReal)) := insert univ (range Ioi)
  have hc : generateFrom C = (inferInstance : MeasurableSpace (WithTop NNReal)) := by
    dsimp [C]
    rw [MeasurableSpace.generateFrom_insert_univ, ← borel_eq_generateFrom_Ioi]
    exact BorelSpace.measurable_eq.symm
  have hp : IsPiSystem C := by
    apply IsPiSystem.insert_univ
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ⊔ t, Ioi_inter_Ioi.symm⟩
  have hs : IsCountablySpanning C := by
    refine ⟨fun _ => univ, fun _ => by simp [C], ?_⟩
    ext x
    constructor
    · intro _; trivial
    · intro _; exact mem_iUnion.mpr ⟨0, trivial⟩
  apply ext_of_generate_finite (image2 (· ×ˢ ·) C C)
    (generateFrom_eq_prod hc hc hs hs).symm (hp.prod hp)
  · rintro _ ⟨S, hS, T, hT, rfl⟩
    apply h S T
    · rcases hS with hS | ⟨s, hs'⟩
      · exact Or.inl hS
      · exact Or.inr ⟨s, hs'.symm⟩
    · rcases hT with hT | ⟨t, ht'⟩
      · exact Or.inl hT
      · exact Or.inr ⟨t, ht'.symm⟩
  · simpa using h univ univ (Or.inl rfl) (Or.inl rfl)
