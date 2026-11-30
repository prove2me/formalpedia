-- Prove2me | solution 1 for BookProof.FockWeightedSchur.wRow_oscCol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T10:01:04.977613+00:00
-- url     : https://prove2.me/submissions/fa2068d6-2b40-4fd4-9dc4-dc491b2709fe

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.wRow_oscCol
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_aa.hex_4b.Thm_BookProof_FockWeightedSchur_oscW_pos
import Theorems.hex_5a.hex_75.Thm_BookProof_FockWeightedSchur_support_oscCol_subset
import Theorems.hex_c6.hex_8b.Thm_BookProof_FockWeightedSchur_sum_pair_le
import Theorems.hex_b9.hex_f4.Thm_BookProof_FockWeightedSchur_norm_oscCol_le
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution : WRowBound oscW oscCol 2 := by

  intro k
  exact sum_pair_le (support_oscCol_subset k) (fun j => norm_nonneg _)
    (fun j => norm_oscCol_le k j) (le_of_lt (oscW_pos k))
