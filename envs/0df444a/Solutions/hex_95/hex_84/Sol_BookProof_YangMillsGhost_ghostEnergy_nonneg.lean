-- Prove2me | solution 1 for BookProof.YangMillsGhost.ghostEnergy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-09-18T05:57:40.517306+00:00
-- url     : https://prove2.me/submissions/34782dcb-8105-4758-8f02-db6c5561a9bc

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

theorem solution {ω : Fin K → ℝ} (hω : ∀ p, 0 ≤ ω p) (S : GConf K) :
    0 ≤ ghostEnergy ω S := by
  simp only [ghostEnergy]
  exact Finset.sum_nonneg fun p _ => hω p
