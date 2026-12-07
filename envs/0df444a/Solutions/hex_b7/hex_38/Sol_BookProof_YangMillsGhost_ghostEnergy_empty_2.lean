-- Prove2me | solution 2 for BookProof.YangMillsGhost.ghostEnergy_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:49.811489+00:00
-- url     : https://prove2.me/submissions/be23b46f-3018-445b-8010-7590c6380dd8

import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
-- Generated from ChapterYangMillsGhostSector.lean — theorem BookProof.YangMillsGhost.ghostEnergy_empty
import Mathlib
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.YangMillsGhost














noncomputable section

open BookProof.HermiteProductCore BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.YangMillsHermite BookProof.YangMillsAbelianEsa
open BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent

variable {K : ℕ}
theorem solution (ω : Fin K → ℝ) : ghostEnergy ω (∅ : GConf K) = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
