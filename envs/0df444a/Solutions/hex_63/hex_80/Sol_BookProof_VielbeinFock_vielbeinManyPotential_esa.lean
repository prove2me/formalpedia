-- Prove2me | solution 1 for BookProof.VielbeinFock.vielbeinManyPotential_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:25:50.202211+00:00
-- url     : https://prove2.me/submissions/5d3d23b1-de28-493a-8b61-6bfa0414beee

-- Generated from ChapterVielbeinFiberFock.lean — solution of BookProof.VielbeinFock.vielbeinManyPotential_esa
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
import Theorems.hex_c4.hex_c6.Thm_BookProof_ScalaronEsa_smoothPotential_essentiallySelfAdjoint
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.VielbeinFock



open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) (n : ℕ) :
    EssentiallySelfAdjointOn (ccDomain (vielbeinSector d n))
      (opCc (vielbeinManyPotential M alpha d om n)
        (contDiff_vielbeinManyPotential M alpha d om n)) := smoothPotential_essentiallySelfAdjoint _ _
