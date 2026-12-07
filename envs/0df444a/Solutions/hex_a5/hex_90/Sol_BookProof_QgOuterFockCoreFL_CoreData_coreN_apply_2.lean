-- Prove2me | solution 2 for BookProof.QgOuterFockCoreFL.CoreData.coreN_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:47.346168+00:00
-- url     : https://prove2.me/submissions/2e9c60c8-098d-4898-9da6-62fbefe63f72

-- Generated from ChapterQgOuterFockCoreFL.lean — theorem BookProof.QgOuterFockCoreFL.CoreData.coreN_apply
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (d : CoreData F)



open BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock
open BookProof.QgOuterFockFL
open BookProof.YangMillsFriedrichs
open BookProof.EsaClosure
open BookProof.QgHermiteOscillator
open BookProof.HermiteProductCore
open Filter Topology

noncomputable section
theorem solution (p : d.C₀) :
    d.coreN p = d.C.op ⟨(p : F), d.gc.le p.2⟩ := by 
  rfl
