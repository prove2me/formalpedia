-- Prove2me | solution 1 for BookProof.StrichartzWave.constCoeffOp_eq_multiplierOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:28:09.361697+00:00
-- url     : https://prove2.me/submissions/48b40700-caaa-4d61-88e1-b012bf6296f7

-- Generated from ChapterWaveUnboundedPotential.lean — solution of BookProof.StrichartzWave.constCoeffOp_eq_multiplierOp
import Mathlib
import Definitions.hex_05.hex_65.Def_ChapterWaveUnboundedPotential
import Theorems.hex_ac.hex_9b.Thm_BookProof_StrichartzWave_fourier_multiplierOp_apply
import Theorems.hex_d7.hex_a0.Thm_BookProof_StrichartzWave_hasTemperateGrowth_symbolFn
import Theorems.hex_a8.hex_d8.Thm_BookProof_StrichartzWave_fourier_constCoeffOp_apply
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.StrichartzWave




open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1000000 in
theorem solution (c : ι → ℝ) (w : ι → V) (κ : ℝ) :
    constCoeffOp c w κ = multiplierOp (symbolFn c w κ) := by

  refine ContinuousLinearMap.ext fun f => ?_
  refine (FourierTransform.fourierCLE ℂ 𝓢(V, ℂ)).injective (SchwartzMap.ext fun x => ?_)
  change (𝓕 (constCoeffOp c w κ f) : 𝓢(V, ℂ)) x
    = (𝓕 (multiplierOp (symbolFn c w κ) f) : 𝓢(V, ℂ)) x
  rw [fourier_constCoeffOp_apply, fourier_multiplierOp_apply (hasTemperateGrowth_symbolFn c w κ)]
