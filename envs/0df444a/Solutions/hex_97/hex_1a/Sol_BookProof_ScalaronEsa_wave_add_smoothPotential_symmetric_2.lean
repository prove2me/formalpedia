-- Prove2me | solution 2 for BookProof.ScalaronEsa.wave_add_smoothPotential_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T11:14:19.736671+00:00
-- url     : https://prove2.me/submissions/3ca64726-4095-4c71-8791-fb4826db265b

import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
-- Generated from ChapterScalaronCoreEsa.lean — solution of BookProof.ScalaronEsa.wave_add_smoothPotential_symmetric
import Mathlib
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Theorems.hex_73.hex_ab.Thm_BookProof_ScalaronEsa_smoothPotential_symmetric
import Theorems.hex_82.hex_7b.Thm_BookProof_ScalaronEsa_waveCc_symmetric
open BookProof.ScalaronEsa



open Filter Topology MeasureTheory SchwartzMap


open BookProof.StrichartzWave BookProof.FarisLavine BookProof.Starobinsky
open BookProof.QuantumGravityDensitized BookProof.StoneBridge BookProof.NavierStokesFlow
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) (W : SpaceTime n → ℝ)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) :
    SymmetricOn (ccDomain (SpaceTime n)) (waveAddSmoothPotential n W hW) := by

  intro x y
  have h1 := waveCc_symmetric n x y
  have h2 := smoothPotential_symmetric W hW x y
  simp only [waveAddSmoothPotential, LinearMap.add_apply, inner_add_left, inner_add_right]
  linear_combination h1 + h2
