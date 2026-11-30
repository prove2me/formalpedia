-- Prove2me | solution 1 for BookProof.SmComparisonFull.deriv_coordinate_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T23:24:16.0272+00:00
-- url     : https://prove2.me/submissions/9c269097-8943-46c7-82f7-b0bd58364cae

-- Generated from ChapterSmComparisonFull.lean — solution of BookProof.SmComparisonFull.deriv_coordinate_esa
import Mathlib
import Definitions.hex_6a.hex_76.Def_ChapterSmComparisonFull
import Theorems.hex_c4.hex_c6.Thm_BookProof_ScalaronEsa_smoothPotential_essentiallySelfAdjoint
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_24.hex_ea.Def_ChapterTensorSumChain
import Definitions.hex_67.hex_8c.Def_ChapterSmComparison
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.SmComparisonFull




open BookProof.FarisLavine BookProof.TensorSumChain
open BookProof.SmComparison BookProof.ScalaronEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open MeasureTheory
open BookProof.ScalaronEsa

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution :
    EssentiallySelfAdjointOn (ccDomain ℝ) (opCc (fun x : ℝ => x ^ 2) contDiff_pow2) := smoothPotential_essentiallySelfAdjoint _ _
