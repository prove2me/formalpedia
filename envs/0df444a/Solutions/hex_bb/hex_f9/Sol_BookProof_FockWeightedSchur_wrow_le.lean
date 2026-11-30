-- Prove2me | solution 1 for BookProof.FockWeightedSchur.wrow_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T09:54:11.524885+00:00
-- url     : https://prove2.me/submissions/247d6950-3f01-43d0-bf11-e0efe2d95e78

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.wrow_le
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_ac.hex_ce.Thm_BookProof_FockWeightedSchur_sum_le_of_vanishing
import Theorems.hex_8d.hex_2e.Thm_BookProof_FockWeightedSchur_w_pos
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
theorem solution (hw : ∀ k, 1 ≤ w k) (hK : WRowBound w col K) (k : ℕ) (L : Finset ℕ) :
    ∑ j ∈ L, ‖(col k) j‖ / w k ≤ K := by

  classical
  have hwk : 0 < w k := w_pos hw k
  refine le_trans (sum_le_of_vanishing (S := (col k).support)
    (fun j => div_nonneg (norm_nonneg _) hwk.le) ?_) ?_
  · intro j hj
    rw [Finsupp.notMem_support_iff.mp hj]
    simp
  · rw [← Finset.sum_div, div_le_iff₀ hwk]
    exact le_trans (hK k) (le_of_eq (by ring))
