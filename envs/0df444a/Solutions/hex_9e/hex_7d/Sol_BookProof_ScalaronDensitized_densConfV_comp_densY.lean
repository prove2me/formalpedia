-- Prove2me | solution 1 for BookProof.ScalaronDensitized.densConfV_comp_densY
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:03:57.168529+00:00
-- url     : https://prove2.me/submissions/799ef728-c0fe-4630-b66e-85dda0dd2864

-- Generated from ChapterScalaronDensitizedTransfer.lean — solution of BookProof.ScalaronDensitized.densConfV_comp_densY
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Theorems.hex_c4.hex_ed.Thm_BookProof_ScalaronDensitized_densConfV_apply
import Theorems.hex_d2.hex_cf.Thm_BookProof_QuantumGravityDensitized_densY_sq
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.ScalaronDensitized




open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {M alpha e : ℝ} (he : 0 ≤ e) :
    densConfV M alpha (densY e) = confV M alpha e := by

  rw [densConfV_apply, densY_sq he]
