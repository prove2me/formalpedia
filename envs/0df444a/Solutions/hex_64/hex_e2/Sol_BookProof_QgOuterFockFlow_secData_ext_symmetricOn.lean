-- Prove2me | solution 1 for BookProof.QgOuterFockFlow.secData_ext_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T10:53:17.954657+00:00
-- url     : https://prove2.me/submissions/cebb5afe-31e0-4fae-9fd3-701246e01418

-- Generated from ChapterQgOuterFockFlow.lean — solution of BookProof.QgOuterFockFlow.secData_ext_symmetricOn
import Mathlib
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Theorems.hex_47.hex_f5.Thm_BookProof_QgOuterFockCoreFL_CoreData_ext_symmetricOn
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL




open Filter Topology
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData

noncomputable section

variable {ι : Type*} (W : WallPot) (Q : QgModeData ι)

set_option maxHeartbeats 1000000 in
theorem solution :
    SymmetricOn (secN W Q).dom (secData W Q).ext := (secData W Q).ext_symmetricOn (secHam_symmetricOn W Q)
