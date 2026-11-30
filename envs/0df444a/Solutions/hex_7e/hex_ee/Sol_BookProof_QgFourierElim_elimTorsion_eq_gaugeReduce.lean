-- Prove2me | solution 1 for BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-02T02:17:06.988769+00:00
-- url     : https://prove2.me/submissions/0c395f98-80ef-4a47-8a91-27d0eea8022d

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Theorems.hex_ee.hex_70.Thm_BookProof_QgFourierElim_elimTorsion_eq_torsionCoef
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_23.hex_64.Def_ChapterQgBrstDerivativeGaugeV2
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL
open BookProof.QgBrstDerivativeGauge

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (k : Mom) (mu nu i : Fin 3) (x : CMode) :
    elimTorsion k mu nu i x = gaugeReduce (extTorsionCoef k mu nu i) x := by

  rw [elimTorsion_eq_torsionCoef, gaugeReduce_extTorsionCoef]
