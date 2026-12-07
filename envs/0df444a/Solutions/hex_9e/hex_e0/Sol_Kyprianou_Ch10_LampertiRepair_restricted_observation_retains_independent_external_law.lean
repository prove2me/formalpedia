-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restricted_observation_retains_independent_external_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:19:50.055945+00:00
-- url     : https://prove2.me/submissions/a960d2e8-cd1e-4c6b-ab81-e20986c3e4a9

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

theorem solution {Ω A K : Type*} (N : MeasurableSpace Ω) [m : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace K]
    (P : Measure Ω) [IsProbabilityMeasure P] (hN : N ≤ m)
    (D : Set Ω) (G : Ω → A) (kill : Ω → K)
    (hD : MeasurableSet[N] D) (hG : Measurable[N] G) (hk : Measurable kill)
    (hi : Indep N (MeasurableSpace.comap kill inferInstance) P) :
    (P.restrict D).map (fun w => (G w,kill w)) =
      ((P.restrict D).map G).prod (P.map kill) := by
  let R := P.restrict D
  let f := fun w => (G w,kill w)
  have hG' : Measurable G := hG.mono hN le_rfl
  have hf : Measurable f := hG'.prodMk hk
  letI : IsFiniteMeasure (R.map f) := Measure.isFiniteMeasure_map R _
  letI : IsProbabilityMeasure (P.map kill) := Measure.isProbabilityMeasure_map hk.aemeasurable
  change R.map f = (R.map G).prod (P.map kill)
  apply Measure.ext_prod
  intro B C hB hC
  rw [Measure.map_apply hf (hB.prod hC), Measure.prod_prod,
    Measure.map_apply hG' hB, Measure.map_apply hk hC]
  change P.restrict D (f ⁻¹' (B ×ˢ C)) = P.restrict D (G ⁻¹' B) * P (kill ⁻¹' C)
  have hPre : f ⁻¹' (B ×ˢ C) = G ⁻¹' B ∩ kill ⁻¹' C := rfl
  rw [hPre, Measure.restrict_apply ((hG' hB).inter (hk hC)), Measure.restrict_apply (hG' hB)]
  rw [show (G ⁻¹' B ∩ kill ⁻¹' C) ∩ D = (G ⁻¹' B ∩ D) ∩ kill ⁻¹' C by
    ext w
    simp only [mem_inter_iff]
    tauto]
  exact (hi.indepSet_of_measurableSet ((hG hB).inter hD)
    (MeasurableSpace.measurableSet_comap.mpr ⟨C,hC,rfl⟩)).measure_inter_eq_mul
