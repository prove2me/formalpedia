-- Prove2me | solution 1 for BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T19:27:03.918358+00:00
-- url     : https://prove2.me/submissions/91950ffd-04e0-4ae2-bf3f-69d49fb8cb76

-- Generated from ChapterNavierStokesMomentumEsa.lean — solution of BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato
import Mathlib
import Definitions.hex_c4.hex_75.Def_ChapterNavierStokesMomentumEsa
import Theorems.hex_72.hex_41.Thm_BookProof_NavierStokesFlow_MomentumEsa_fockSymbol_nonneg
import Theorems.hex_82.hex_1f.Thm_BookProof_NavierStokesFlow_IkebeKato_ikebeKato_momentum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.MomentumEsa





open LpNat BookProof.FarisLavine IkebeKato FarisLavineLift DiagonalEsa

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ → ℝ) (hn : ∀ k, 0 ≤ n k) :
    EssentiallySelfAdjointOn (lpFiniteModes Config)
      ((diagMax (fockSymbol n)).comp
        (Submodule.inclusion (finiteModes_le_maxDom (fockSymbol n)))) := ikebeKato_momentum _ (fockSymbol_nonneg n hn)
