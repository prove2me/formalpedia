-- Prove2me | solution 1 for e7_past_rectangle_mass_eq_of_joint_map
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:41:28.36921+00:00
-- url     : https://prove2.me/submissions/6bfc0b1a-20c6-4c81-9965-348acee307da

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (m : ℕ)
    (pastX : Ω → (Fin m → E)) (pastY : Ω' → (Fin m → E))
    (hpastX : Measurable pastX) (hpastY : Measurable pastY)
    (B : Fin m → Set E)
    (hB : ∀ i, MeasurableSet (B i))
    (hpast : Measure.map pastX P = Measure.map pastY Q) :
    P {ω | ∀ i, pastX ω i ∈ B i} =
      Q {ω | ∀ i, pastY ω i ∈ B i} := by
  have hmeas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
  have h1 : {ω | ∀ i, pastX ω i ∈ B i} = pastX ⁻¹' (Set.univ.pi B) := by ext ω; simp
  have h2 : {ω | ∀ i, pastY ω i ∈ B i} = pastY ⁻¹' (Set.univ.pi B) := by ext ω; simp
  rw [h1, h2, ← Measure.map_apply hpastX hmeas, ← Measure.map_apply hpastY hmeas, hpast]
