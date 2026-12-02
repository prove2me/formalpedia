-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.residualLifetimeIterateBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:36:41.418285+00:00
-- url     : https://prove2.me/submissions/9ed80cdc-109f-46ae-83ca-106d23d8c6b7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_69.hex_67.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTelescopingV2
import Theorems.hex_9d.hex_82.Thm_Kyprianou_Ch06_Bridges_tailResidualMonoV2
import Theorems.hex_82.hex_fb.Thm_Kyprianou_Ch06_Bridges_tailResidualAddV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤) :
    ((((life.untopD 0 - s : NNReal) : WithTop NNReal).untopD 0 - t : NNReal) :
      WithTop NNReal) =
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ∧
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤
        ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
  have hTele : ((((life.untopD 0 - s : NNReal) : WithTop NNReal).untopD 0 - t :
      NNReal) : WithTop NNReal) =
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) := by
    exact Kyprianou.Ch06.Bridges.residualLifetimeTelescopingV2 life s t h
  have hAdd : ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) =
      ((life.untopD 0 - s - t : NNReal) : WithTop NNReal) := by
    exact Kyprianou.Ch06.Bridges.tailResidualAddV2 life s t h
  have hle : s ≤ s + t := by
    exact le_add_of_nonneg_right zero_le
  have hMono : ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤
      ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
    exact Kyprianou.Ch06.Bridges.tailResidualMonoV2 life s (s + t) hle h
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftFst : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      (a.1 - s, a.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProj
    exact hl
  have hLifeComp : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      excursionLifetimeV2 a.2) := by
    exact hLifeMeas.comp measurable_snd
  have hAddSymm : ((life.untopD 0 - s - t : NNReal) : WithTop NNReal) =
      ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) := by
    exact hAdd.symm
  have hMonoAdd : ((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤
      ((life.untopD 0 - s : NNReal) : WithTop NNReal) := by
    exact hMono
  exact ⟨hTele, hMonoAdd⟩
