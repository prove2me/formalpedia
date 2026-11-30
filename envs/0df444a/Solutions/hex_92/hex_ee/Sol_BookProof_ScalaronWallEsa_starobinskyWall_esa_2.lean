-- Prove2me | solution 2 for BookProof.ScalaronWallEsa.starobinskyWall_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-18T11:12:24.142205+00:00
-- url     : https://prove2.me/submissions/dabf7bc8-59d0-48d7-8db9-1c4d4a63b082

import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_b8.hex_3e.Def_ChapterWeakSecondDerivative
-- Generated from ChapterScalaronWallEsa.lean — solution of BookProof.ScalaronWallEsa.starobinskyWall_esa
import Mathlib
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Theorems.hex_fb.hex_8f.Thm_BookProof_ScalaronWallEsa_wallHam_essentiallySelfAdjoint
import Theorems.hex_45.hex_df.Thm_BookProof_ScalaronEsa_contDiff_starobinskyV
import Theorems.hex_99.hex_0f.Thm_BookProof_Starobinsky_starobinskyV_nonneg
open BookProof.ScalaronWallEsa













open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.StrichartzWave BookProof.ScalaronEsa
open BookProof.Starobinsky BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.WeakSecondDeriv

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {M alpha : ℝ} (halpha : 0 < alpha) :
    EssentiallySelfAdjointOn (ccDomain ℝ)
      (wallHam (fun phi : ℝ => starobinskyV M alpha phi) (contDiff_starobinskyV M alpha)) := wallHam_essentiallySelfAdjoint _ _ (fun phi => starobinskyV_nonneg halpha phi)
