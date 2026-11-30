-- Prove2me | solution 1 for BookProof.ScalaronDensitized.physConfOp_quadForm_ge
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:07:46.653764+00:00
-- url     : https://prove2.me/submissions/50467223-1b3c-4b0c-bbd2-7c7d866b8f31

-- Generated from ChapterScalaronDensitizedTransfer.lean — solution of BookProof.ScalaronDensitized.physConfOp_quadForm_ge
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Theorems.hex_d6.hex_25.Thm_BookProof_ScalaronDensitized_multOp_quadForm_ge
import Theorems.hex_82.hex_63.Thm_BookProof_Starobinsky_confV_ge
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.ScalaronDensitized




open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)
variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1000000 in
theorem solution (halpha : 0 < alpha) (f : physConfCore M alpha) :
    -(M ^ 4 / (16 * alpha)) * ‖(f : Lp ℂ 2 physMeasure)‖ ^ 2
      ≤ quadForm ((physConfCore M alpha).subtype.comp (physConfOp M alpha)) f :=
  multOp_quadForm_ge physMeasure (measurable_confV M alpha)
      (fun e => confV_ge halpha e) f
