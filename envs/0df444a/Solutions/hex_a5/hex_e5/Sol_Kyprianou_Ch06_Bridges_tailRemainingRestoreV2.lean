-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T23:08:42.388272+00:00
-- url     : https://prove2.me/submissions/926f22ed-a131-4b06-87cd-a9b3e68dc965

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
import Theorems.hex_e3.hex_4c.Thm_Kyprianou_Ch06_Bridges_tailShiftSubRestoreV2
import Theorems.hex_23.hex_13.Thm_Kyprianou_Ch06_Bridges_tailShiftPriorSubsetZeroFiberV2
import Theorems.hex_19.hex_5a.Thm_Kyprianou_Ch06_Bridges_tailShiftTailSubsetPosFiberV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    (s : WithTop NNReal) < l → l ≠ ⊤ → l.untopD 0 - s + s = l.untopD 0 := by
  intro hlt hne
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPosPt := Kyprianou.Ch06.Bridges.tailShiftPosV2
  have hSubRestore := Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2
  have hZeroFib := Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2 s
  have hPosFib := Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2 s
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hShiftUse := hShift
  have hUnionUse := hUnionTail
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have hst : s ≤ t := le_of_lt (WithTop.coe_lt_coe.mp (ht.symm ▸ hlt))
  have hU : l.untopD 0 = t := by rw [ht.symm, WithTop.untopD_coe]
  rw [hU]
  exact tsub_add_cancel_of_le hst
