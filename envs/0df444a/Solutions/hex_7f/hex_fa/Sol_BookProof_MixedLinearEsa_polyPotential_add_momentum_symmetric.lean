-- Prove2me | solution 1 for BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T22:05:11.634418+00:00
-- url     : https://prove2.me/submissions/cfa0e0d0-8399-4739-a3b6-d56d47891ee7

-- Generated from ChapterMixedLinearEsa.lean — solution of BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Theorems.hex_1d.hex_ac.Thm_BookProof_MixedLinearEsa_potMomOp_symmetric
import Theorems.hex_49.hex_4e.Thm_BookProof_MixedLinearEsa_hasTemperateGrowth_polyPotential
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
theorem solution (c : ℕ → ℝ) (n : ℕ) (m : V) :
    SymmetricOn (schwartzDomain V) (opL2 (potMomOp (polyPotential c n m) m)) := potMomOp_symmetric _ (hasTemperateGrowth_polyPotential c n m) m
