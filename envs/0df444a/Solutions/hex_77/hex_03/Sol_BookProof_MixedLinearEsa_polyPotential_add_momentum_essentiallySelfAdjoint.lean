-- Prove2me | solution 1 for BookProof.MixedLinearEsa.polyPotential_add_momentum_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T22:04:57.748604+00:00
-- url     : https://prove2.me/submissions/663b7457-7af7-48e4-83f2-d2a1de0cb15b

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.polyPotential_add_momentum_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_04.hex_a7.Thm_BookProof_MixedLinearEsa_potMomOp_essentiallySelfAdjoint
import Theorems.hex_49.hex_4e.Thm_BookProof_MixedLinearEsa_hasTemperateGrowth_polyPotential
import Theorems.hex_fd.hex_6d.Thm_BookProof_MixedLinearEsa_contDiff_polyPhase
import Theorems.hex_42.hex_45.Thm_BookProof_MixedLinearEsa_hasDerivAt_polyPhase_line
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
theorem solution (c : ℕ → ℝ) (n : ℕ) {m : V}
    (hm : m ≠ 0) :
    EssentiallySelfAdjointOn (schwartzDomain V) (opL2 (potMomOp (polyPotential c n m) m)) :=
  potMomOp_essentiallySelfAdjoint (hasTemperateGrowth_polyPotential c n m)
      (contDiff_polyPhase c n m) (hasDerivAt_polyPhase_line c n hm)
