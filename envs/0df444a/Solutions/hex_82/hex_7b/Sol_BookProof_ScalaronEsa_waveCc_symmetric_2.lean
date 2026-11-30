-- Prove2me | solution 2 for BookProof.ScalaronEsa.waveCc_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T11:13:51.637002+00:00
-- url     : https://prove2.me/submissions/85de6d1d-80ea-4f52-a97b-5fff451fd8e5

import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
-- Generated from ChapterScalaronCoreEsa.lean — solution of BookProof.ScalaronEsa.waveCc_symmetric
import Mathlib
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Theorems.hex_b6.hex_cf.Thm_BookProof_ScalaronEsa_symmetricOn_inclusion
import Theorems.hex_3d.hex_3d.Thm_BookProof_StrichartzWave_wave_symmetric
open BookProof.ScalaronEsa



open Filter Topology MeasureTheory SchwartzMap


open BookProof.StrichartzWave BookProof.FarisLavine BookProof.Starobinsky
open BookProof.QuantumGravityDensitized BookProof.StoneBridge BookProof.NavierStokesFlow
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) : SymmetricOn (ccDomain (SpaceTime n)) (waveCc n) := symmetricOn_inclusion _ _ (wave_symmetric n 0)
