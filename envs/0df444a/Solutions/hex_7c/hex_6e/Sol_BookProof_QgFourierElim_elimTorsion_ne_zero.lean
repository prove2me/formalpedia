-- Prove2me | solution 1 for BookProof.QgFourierElim.elimTorsion_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T21:36:40.524911+00:00
-- url     : https://prove2.me/submissions/ab42dc8c-3d59-4780-884f-b17a4651fd14

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.elimTorsion_ne_zero
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution :
    elimTorsion (fun _ => (1 : ℤ)) 0 1 0 ((fun _ => (1 : ℤ)), 1, 0) ≠ 0 := by

  simp only [elimTorsion, elimD]
  norm_num [Prod.ext_iff]
