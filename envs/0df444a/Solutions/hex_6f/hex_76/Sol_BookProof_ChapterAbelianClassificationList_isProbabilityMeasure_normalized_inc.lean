-- Prove2me | solution 1 for BookProof.ChapterAbelianClassificationList.isProbabilityMeasure_normalized_inc
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T20:40:34.287463+00:00
-- url     : https://prove2.me/submissions/ec220e44-04bb-45e1-a07a-97f38d61023b

-- Generated from ChapterAbelianClassificationList.lean — solution of BookProof.ChapterAbelianClassificationList.isProbabilityMeasure_normalized_inc
import Mathlib
import Definitions.hex_f1.hex_73.Def_ChapterAbelianClassificationList
import Theorems.hex_41.hex_8d.Thm_BookProof_ChapterLpScaleMeasure_isProbabilityMeasure_inv_smul
import Definitions.hex_58.hex_69.Def_ChapterMeasureAtomicDiffuse
import Definitions.hex_8d.hex_72.Def_ChapterAtomicDiagonalModel
import Definitions.hex_e2.hex_08.Def_ChapterDiffuseUnitaryModel
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_2a.hex_3c.Def_ChapterLpRestrictSplit
import Definitions.hex_09.hex_26.Def_ChapterLpScaleMeasure
open BookProof.ChapterAbelianClassificationList



noncomputable section

open MeasureTheory ProbabilityTheory


open BookProof.ChapterMeasureAtomicDiffuse BookProof.ChapterAtomicDiagonalModel
open BookProof.ChapterDiffuseUnitaryModel BookProof.ChapterLinftyMultiplication
open BookProof.ChapterLpRestrictSplit BookProof.ChapterLpScaleMeasure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (nu : Measure ℝ) [IsFiniteMeasure nu] [NullSingletonClass nu]

set_option maxHeartbeats 1000000 in
theorem solution (hne : nu Set.univ ≠ 0) :
    IsProbabilityMeasure (normalized nu) := isProbabilityMeasure_inv_smul hne
