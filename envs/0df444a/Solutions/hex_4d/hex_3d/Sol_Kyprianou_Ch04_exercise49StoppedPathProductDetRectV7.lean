-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedPathProductDetRectV7
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:43:21.350162+00:00
-- url     : https://prove2.me/submissions/b454b06d-4d07-45e7-a120-6e620b9f5c5f

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (s : NNReal) (B : Set Ω) (hB : MeasurableSet[F s] B)
    (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    P (B ∩ {w | -X s w ∈ A} ∩ {w | (fun u => X (s + u) w - X s w) ∈ C})
      = P (B ∩ {w | -X s w ∈ A}) * (Measure.map (fun w u => X u w) P) C := by
  have hXs : Measurable[F s] (X s) := (hProg.stronglyAdapted s).measurable
  have hXt : ∀ t, Measurable (X t) := fun t =>
    ((hProg.stronglyAdapted t).measurable).mono (F.le t) le_rfl
  have hB' : MeasurableSet[F s] (B ∩ {w | -X s w ∈ A}) := hB.inter (hXs.neg hA)
  have hg : Measurable (fun w (u : NNReal) => X (s+u) w - X s w) :=
    measurable_pi_lambda _ (fun u => (hXt (s+u)).sub (hXt s))
  have hD := congrArg (fun μ : Measure (NNReal → ℝ) => μ C) (hDet s _ hB')
  simp only [Measure.smul_apply, smul_eq_mul] at hD
  rw [Measure.map_apply hg hC, Measure.restrict_apply (hg hC)] at hD
  rw [← hD, Set.inter_comm]
  rfl
