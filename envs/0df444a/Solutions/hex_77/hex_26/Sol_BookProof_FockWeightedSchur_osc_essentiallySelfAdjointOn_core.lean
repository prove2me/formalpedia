-- Prove2me | solution 1 for BookProof.FockWeightedSchur.osc_essentiallySelfAdjointOn_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T11:24:41.667352+00:00
-- url     : https://prove2.me/submissions/c66c701f-b249-4145-8c5c-edd937900354
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.osc_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_11.hex_c7.Thm_BookProof_FockWeightedSchur_dGamma_essentiallySelfAdjointOn_core_w
import Theorems.hex_c8.hex_3d.Thm_BookProof_FockWeightedSchur_oscW_ge_one
import Theorems.hex_e2.hex_b8.Thm_BookProof_FockWeightedSchur_isHermCol_oscCol
import Theorems.hex_8c.hex_01.Thm_BookProof_FockWeightedSchur_wRow_oscCol
import Theorems.hex_81.hex_ab.Thm_BookProof_FockWeightedSchur_wCol_oscCol
import Theorems.hex_b8.hex_33.Thm_BookProof_FockWeightedSchur_wComm_oscCol
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.FockSecondQuantization

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp oscCol) :=
  dGamma_essentiallySelfAdjointOn_core_w (w := oscW) (K := 2) (B := 4) oscW_ge_one
      isHermCol_oscCol wRow_oscCol wCol_oscCol (by norm_num) wComm_oscCol
