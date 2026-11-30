-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:49:37.989087+00:00
-- url     : https://prove2.me/submissions/e6b32766-e957-44fe-a864-191aba47b847

import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct the completed natural filtration for the normalised Chapter 6 process on a complete probability space and obtain right continuity and the Chapter 6 filtration conditions. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F ∧
      F.IsRightContinuous ∧ Kyprianou.Ch06.IsFiltration (fun t => F t) := by
  dsimp only
  rcases h with ⟨hm,hz,hl,hi,hr⟩
  let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hy : ProbabilityTheory.IsLevyProcess Y P :=
    Kyprianou.Ch06.realLevyComponentsToPublished P X hm hz hl hi hr
  have hmeas (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0
    · simp [Y,ht]
    · simpa [Y,ht] using hm t
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Y hmeas
  exact ⟨F,hF,Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P Y hy F hF,
    F.mono', F.le'⟩
