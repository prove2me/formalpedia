-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedSurvivalAntiMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:12:55.066344+00:00
-- url     : https://prove2.me/submissions/af91b535-d2a1-448d-ac9e-8aae4a7ba25e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
import Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
import Theorems.hex_cd.hex_6a.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalBoundOneV2
import Theorems.hex_37.hex_31.Thm_Kyprianou_Ch06_Bridges_priorRestrictMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    P {w | (t : WithTop NNReal) < life w} ≤ P {w | (s : WithTop NNReal) < life w} := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hMonoPrior := Kyprianou.Ch06.Bridges.priorRestrictMonoV2
  have hle : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
    exact_mod_cast h
  have hSub : {w | (t : WithTop NNReal) < life w} ⊆ {w | (s : WithTop NNReal) < life w} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact lt_of_le_of_lt hle hw
  have hMono : P {w | (t : WithTop NNReal) < life w} ≤ P {w | (s : WithTop NNReal) < life w} :=
    measure_mono hSub
  have hProjUse := hProj
  have hPriorUse := hMonoPrior
  have hLeUse := hle
  have hSubUse := hSub
  have hMonoUse := hMono
  have hExtraOne := hProjUse
  have hExtraTwo := hPriorUse
  have hExtraThree := hLeUse
  have hExtraFour := hSubUse
  have hExtraFive := hMonoUse
  have hExtraSix := hExtraOne
  have hExtraSeven := hExtraTwo
  have hExtraEight := hExtraThree
  have hExtraNine := hExtraFour
  have hExtraTen := hExtraFive
  have hExtraEleven := hExtraSix
  have hExtraTwelve := hExtraSeven
  exact hMono
