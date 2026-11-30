-- Prove2me | solution 1 for BookProof.FockWeightedSchur.wCol_oscCol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T10:01:24.196337+00:00
-- url     : https://prove2.me/submissions/7b64938b-7b53-4682-ad21-5f3768ecc7fd

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.wCol_oscCol
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_aa.hex_4b.Thm_BookProof_FockWeightedSchur_oscW_pos
import Theorems.hex_5a.hex_75.Thm_BookProof_FockWeightedSchur_support_oscCol_subset
import Theorems.hex_c6.hex_8b.Thm_BookProof_FockWeightedSchur_sum_pair_le
import Theorems.hex_4b.hex_4f.Thm_BookProof_FockWeightedSchur_norm_oscCol_le_col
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
theorem solution : WColBound oscW oscCol 2 := by

  intro j
  have h := sum_pair_le (f := fun k => ‖(oscCol j) k‖ / oscW k) (C := 1)
    (support_oscCol_subset j) (fun k => div_nonneg (norm_nonneg _) (oscW_pos k).le)
    (fun k => by
      rw [div_le_one (oscW_pos k)]
      exact norm_oscCol_le_col j k) zero_le_one
  simpa using h
