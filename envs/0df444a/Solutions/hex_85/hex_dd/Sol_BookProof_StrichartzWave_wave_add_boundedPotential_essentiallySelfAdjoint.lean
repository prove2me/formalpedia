-- Prove2me | solution 1 for BookProof.StrichartzWave.wave_add_boundedPotential_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:25:58.084334+00:00
-- url     : https://prove2.me/submissions/d3f634f4-6ed5-46eb-af4b-f0b97229bb96

-- Generated from ChapterWaveBoundedPotential.lean — solution of BookProof.StrichartzWave.wave_add_boundedPotential_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_9f.hex_6b.Def_ChapterWaveBoundedPotential
import Theorems.hex_15.hex_89.Thm_BookProof_StrichartzWave_mulL2_symmetric
import Theorems.hex_4a.hex_da.Thm_BookProof_KatoRellich_essentiallySelfAdjointOn_add_bounded
import Theorems.hex_7e.hex_b2.Thm_BookProof_StrichartzWave_wave_essentiallySelfAdjoint
import Theorems.hex_3d.hex_3d.Thm_BookProof_StrichartzWave_wave_symmetric
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.StrichartzWave




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ)
    (W : Lp ℂ (⊤ : ℝ≥0∞) (volume : Measure (SpaceTime n)))
    (hW : ∀ᵐ x ∂(volume : Measure (SpaceTime n)), (starRingEnd ℂ) (W x) = W x) :
    BookProof.FarisLavine.EssentiallySelfAdjointOn (schwartzDomain (SpaceTime n))
      (opL2 (waveOp n 0) +
        ((mulL2 W).toLinearMap ∘ₗ (schwartzDomain (SpaceTime n)).subtype)) :=
  BookProof.KatoRellich.essentiallySelfAdjointOn_add_bounded _ (wave_symmetric n 0)
      (wave_essentiallySelfAdjoint n 0) (mulL2 W) (mulL2_symmetric W hW)
