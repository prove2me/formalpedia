-- Prove2me | solution 1 for BookProof.ScalaronFiberFL.hamS_apply
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-16T20:29:40.197146+00:00
-- url     : https://prove2.me/submissions/ddedec43-8a5c-4785-8dea-ab40958516ec

-- Generated from ChapterScalaronFiberFL.lean — solution of BookProof.ScalaronFiberFL.hamS_apply
import Mathlib
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
open BookProof.ScalaronFiberFL




open MeasureTheory SchwartzMap
open BookProof.StrichartzWave
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallEsaSemibounded BookProof.WallEsaBddBelow
open BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.SchrodingerCutoff BookProof.FriedrichsExtension

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (W : WallPot) (s : ℝ)

set_option maxHeartbeats 1000000 in
theorem solution (W : WallPot) (s : ℝ) (f : ccSchwartz ℝ) (x : ℝ) :
    hamS W s f x
      = -deriv (deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x + (W.pot s x : ℂ) * (f : 𝓢(ℝ, ℂ)) x := by

  simp [hamS, kinOpR_apply]
