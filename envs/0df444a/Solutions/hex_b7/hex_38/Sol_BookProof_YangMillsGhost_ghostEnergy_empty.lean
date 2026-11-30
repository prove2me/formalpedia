-- Prove2me | solution 1 for BookProof.YangMillsGhost.ghostEnergy_empty
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-09-18T05:57:39.470063+00:00
-- url     : https://prove2.me/submissions/5591a4dd-8683-47b4-8f21-65731e4e0568

import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Mathlib
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector

open BookProof.YangMillsGhost

variable {K : ℕ}

theorem solution (ω : Fin K → ℝ) : ghostEnergy ω (∅ : GConf K) = 0 := by
  simp [ghostEnergy]
