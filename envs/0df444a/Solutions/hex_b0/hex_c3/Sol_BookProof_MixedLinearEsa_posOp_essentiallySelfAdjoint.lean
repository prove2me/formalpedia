-- Prove2me | solution 1 for BookProof.MixedLinearEsa.posOp_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:58:33.840534+00:00
-- url     : https://prove2.me/submissions/642a3db7-9b43-40a4-bbf2-0247196b704d

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.posOp_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_d8.hex_06.Thm_BookProof_MixedLinearEsa_posOp_deficiencyTrivialAt
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.MixedLinearEsa




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (b : V) :
    EssentiallySelfAdjointOn (schwartzDomain V) (opL2 (posOp b)) := ⟨posOp_deficiencyTrivialAt b (by simp), posOp_deficiencyTrivialAt b (by simp)⟩
