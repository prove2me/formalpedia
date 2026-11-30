-- Prove2me | solution 1 for BookProof.NsSpatialMultiplier.spatialMomentum_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T08:20:31.488145+00:00
-- url     : https://prove2.me/submissions/3cb9c9c3-8b0e-45df-8e20-227a9a7f1af4

-- Generated from ChapterNsSpatialMomentumMultiplier.lean — solution of BookProof.NsSpatialMultiplier.spatialMomentum_esa
import Mathlib
import Definitions.hex_f6.hex_c5.Def_ChapterNsSpatialMomentumMultiplier
import Theorems.hex_2b.hex_69.Thm_BookProof_FourierMultiplierEsa_firstOrderOp_essentiallySelfAdjoint
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.NsSpatialMultiplier




open MeasureTheory SchwartzMap FourierTransform
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
variable (V) in

set_option maxHeartbeats 1000000 in
theorem solution (c : ι → ℝ) (w : ι → V) :
    BookProof.FarisLavine.EssentiallySelfAdjointOn (schwartzDomain V)
      (opL2 (firstOrderOp c w)) := firstOrderOp_essentiallySelfAdjoint c w
