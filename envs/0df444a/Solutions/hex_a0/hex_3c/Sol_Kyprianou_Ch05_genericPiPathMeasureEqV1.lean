-- Prove2me | solution 1 for Kyprianou.Ch05.genericPiPathMeasureEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:16:41.94706+00:00
-- url     : https://prove2.me/submissions/e88f4a0f-b4ca-4a78-9c2a-32e20f7d40ee

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {E I : Type} [MeasurableSpace E] (mu nu : Measure (I → E))
    (hFinite : mu univ ≠ ⊤)
    (hCyl : ∀ (J : Finset I) (B : I → Set E),
      (∀ i ∈ J, MeasurableSet (B i)) →
      mu (Set.pi (J : Set I) B) = nu (Set.pi (J : Set I) B)) : mu = nu := by
  have huniv : mu univ = nu univ := by
    simpa using hCyl ∅ (fun _ => univ) (by simp)
  letI : IsFiniteMeasure mu := ⟨lt_top_iff_ne_top.2 hFinite⟩
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
      (fun i => (MeasurableSet.univ : MeasurableSet (univ : Set E)))) ?_ huniv
  rintro S ⟨J,B,hB,rfl⟩
  exact hCyl J B fun i _ => hB i (mem_univ i)

