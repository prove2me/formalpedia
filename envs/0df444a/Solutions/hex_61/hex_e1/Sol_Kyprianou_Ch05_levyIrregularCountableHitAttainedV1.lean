-- Prove2me | solution 1 for Kyprianou.Ch05.levyIrregularCountableHitAttainedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:35:50.685091+00:00
-- url     : https://prove2.me/submissions/199788b3-fe02-4819-90fd-f9411cad77e0

import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
import Theorems.hex_cc.hex_3e.Thm_Kyprianou_Ch05_countableHitClockAttainOrNearZeroV1
import Theorems.hex_ec.hex_3d.Thm_Kyprianou_Ch05_levyIrregularNoPoststopNearHitsV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Irregularity excludes unattained finite entrance clocks by the
strong Markov property and right continuity. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) (hy : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    ∀ᵐ w ∂P, let τ := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w
      τ ≠ ⊤ → ∃ j, X (τ.untopD 0) w = y j := by
  let τ (w : Ω) := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w
  have hτ := Kyprianou.Ch05.levyCountableHitClockV1 P F X hX hF y
  have hn := Kyprianou.Ch05.levyIrregularNoPoststopNearHitsV1 P F X hX hF y hirreg τ hτ
  filter_upwards [hn,hX.cadlag_ae] with w hw hc
  change τ w ≠ ⊤ → ∃ j, X ((τ w).untopD 0) w = y j
  intro hfin
  have he : τ w = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    cases h : τ w with
    | top => exact (hfin h).elim
    | coe t => rfl
  have h := Kyprianou.Ch05.countableHitClockAttainOrNearZeroV1
    (fun t => X t w) y ((τ w).untopD 0) hy (hc _).1
    (by simpa only [τ, Kyprianou.Ch03.firstHittingTime, mem_singleton_iff] using he)
  exact h.resolve_right (fun hbad => hw hfin hbad.1 hbad.2)
