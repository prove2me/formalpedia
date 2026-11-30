-- Prove2me | solution 1 for BookProof.ChapterSeparableL2Model.measurable_coordMap
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T02:43:25.012099+00:00
-- url     : https://prove2.me/submissions/92cddabc-9893-4091-8e07-6f60c5c2e1f3

-- Generated from ChapterSeparableL2Model.lean — solution of BookProof.ChapterSeparableL2Model.measurable_coordMap
import Mathlib
import Definitions.hex_f7.hex_30.Def_ChapterSeparableL2Model
import Theorems.hex_34.hex_c2.Thm_BookProof_ChapterSeparableL2Model_continuous_coordMap
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Definitions.hex_e7.hex_00.Def_ChapterAbelianDirectSum
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_ca.hex_38.Def_ChapterStandardBorelClassification
import Definitions.hex_95.hex_dc.Def_ChapterWignerSymmetry
open BookProof.ChapterSeparableL2Model



noncomputable section

open MeasureTheory TopologicalSpace


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterAbelianCyclicModel
open BookProof.ChapterAbelianDirectSum BookProof.ChapterLinftyMultiplication
open BookProof.ChapterStandardBorelClassification
open BookProof.ChapterWignerSymmetry

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] (mu : Measure Y) [IsFiniteMeasure mu] [mu.WeaklyRegular]
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (D : Set C(Y, ℂ)) [Countable D]

set_option maxHeartbeats 1000000 in
theorem solution : Measurable (coordMap D) := (continuous_coordMap D).measurable
