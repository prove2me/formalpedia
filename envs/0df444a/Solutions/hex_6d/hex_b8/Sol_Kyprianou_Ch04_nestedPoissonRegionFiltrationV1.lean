-- Prove2me | solution 1 for Kyprianou.Ch04.nestedPoissonRegionFiltrationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:33.378833+00:00
-- url     : https://prove2.me/submissions/95375e48-c683-44be-9d9b-272b158d77c1

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open LevyStochCalc.Poisson MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- The evaluation sigma fields of an increasing sequence of regions constitute a filtration. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (R : ℕ → Set (ℝ × ℝ)) (hR : Monotone R) :
    ∃ F : Filtration ℕ inferInstance, ∀ i,
      F i = ⨆ C ∈ {C : Set (ℝ × ℝ) | C ⊆ R i ∧ MeasurableSet C},
        MeasurableSpace.comap (fun w => N.N w C) inferInstance := by
  let L (i : ℕ) := ⨆ C ∈ {C : Set (ℝ × ℝ) | C ⊆ R i ∧ MeasurableSet C},
    MeasurableSpace.comap (fun w => N.N w C) inferInstance
  have hm : Monotone L := by
    intro i j hij
    apply iSup_le
    intro C
    apply iSup_le
    intro hC
    exact le_iSup_of_le C (le_iSup_of_le ⟨hC.1.trans (hR hij),hC.2⟩ le_rfl)
  have hle (i : ℕ) : L i ≤ (inferInstance : MeasurableSpace Ω) := by
    apply iSup_le
    intro C
    apply iSup_le
    intro hC
    exact (N.measurable_eval hC.2).comap_le
  exact ⟨{seq := L, mono' := hm, le' := hle},fun _ => rfl⟩
