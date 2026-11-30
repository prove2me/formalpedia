-- Prove2me | solution 1 for BookProof.ChapterSolovaySeparableExistence.separable_carrier_tail_infinite_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-02T13:25:09.449298+00:00
-- url     : https://prove2.me/submissions/40d86d6e-a8a0-4e06-8a8a-fab8f104169f

-- Generated from ChapterSolovaySeparableExistence.lean — solution of BookProof.ChapterSolovaySeparableExistence.separable_carrier_tail_infinite_dimensional
import Mathlib
import Definitions.hex_90.hex_0a.Def_ChapterSolovaySeparableExistence
import Theorems.hex_af.hex_12.Thm_BookProof_ChapterSolovayTailDimension_tail_infinite_dimensional
import Definitions.hex_c0.hex_cd.Def_ChapterSolovayCoordinates
import Definitions.hex_7d.hex_56.Def_PhysMeasureBasis
open BookProof.ChapterSolovaySeparableExistence



noncomputable section

open MeasureTheory ProbabilityTheory


open BookProof.ChapterSolovayCoordinates
open PhysMeasureBasis

set_option maxHeartbeats 1000000 in
theorem solution :
    ¬ FiniteDimensional ℝ _root_.InnerTail := BookProof.ChapterSolovayTailDimension.tail_infinite_dimensional
