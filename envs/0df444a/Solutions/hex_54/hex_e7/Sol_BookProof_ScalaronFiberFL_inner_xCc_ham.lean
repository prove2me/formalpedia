-- Prove2me | solution 1 for BookProof.ScalaronFiberFL.inner_xCc_ham
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-25T06:42:22.062517+00:00
-- url     : https://prove2.me/submissions/9d8a5180-bc8c-47af-ac8d-0b5c74785485

import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Theorems.hex_53.hex_6e.Thm_BookProof_ScalaronFiberFL_ham_eq_toLp
import Theorems.hex_9f.hex_d7.Thm_BookProof_ScalaronFiberFL_hamS_apply
-- Generated from ChapterScalaronFiberFL.lean — theorem BookProof.ScalaronFiberFL.inner_xCc_ham
open BookProof.ScalaronEsa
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
theorem solution (W : WallPot) (s : ℝ) (f g : ccSchwartz ℝ) :
    (inner ℂ (xCc (ccEquiv ℝ g)) (W.ham s (ccEquiv ℝ f)) : ℂ)
      = ∫ y : ℝ, (y : ℂ) * ((starRingEnd ℂ) ((g : 𝓢(ℝ, ℂ)) y)
          * (-deriv (deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) y
            + (W.pot s y : ℂ) * (f : 𝓢(ℝ, ℂ)) y)) := by
  have hx : xCc (ccEquiv ℝ g) =
      (mulCc (fun x : ℝ => x) contDiff_id g).toLp 2 (volume : Measure ℝ) := by
    simp [xCc, opCc]
  rw [hx, BookProof.ScalaronFiberFL.ham_eq_toLp, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (mulCc (fun x : ℝ => x) contDiff_id g) 2 volume,
    SchwartzMap.coeFn_toLp (hamS W s f) 2 volume] with y hy1 hy2
  rw [hy1, hy2, BookProof.ScalaronFiberFL.hamS_apply]
  have hm : (mulCc (fun x : ℝ => x) contDiff_id g) y = (y : ℂ) * (g : 𝓢(ℝ, ℂ)) y := rfl
  rw [hm]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring
