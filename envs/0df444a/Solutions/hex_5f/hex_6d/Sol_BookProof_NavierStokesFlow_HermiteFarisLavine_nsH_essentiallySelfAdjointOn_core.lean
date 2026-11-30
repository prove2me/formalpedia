-- Prove2me | solution 1 for BookProof.NavierStokesFlow.HermiteFarisLavine.nsH_essentiallySelfAdjointOn_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T19:53:44.096751+00:00
-- url     : https://prove2.me/submissions/7909d91a-2f95-44e2-aa38-c50cb56655a7

-- Generated from ChapterNavierStokesHermiteFarisLavine.lean — solution of BookProof.NavierStokesFlow.HermiteFarisLavine.nsH_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Theorems.hex_df.hex_33.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_nsH_symmetricOn
import Theorems.hex_b2.hex_c0.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_nsH_relative_bound
import Theorems.hex_e6.hex_48.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_nsH_commForm_bound
import Theorems.hex_4e.hex_5f.Thm_BookProof_NavierStokesFlow_IkebeKato_essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.HermiteFarisLavine



open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato

variable {κ : ℝ}
variable {x : maxDom (oscSymbol κ)}

set_option maxHeartbeats 1000000 in
theorem solution (hκ : 0 ≤ κ) :
    EssentiallySelfAdjointOn (lpFiniteModes ℕ)
      ((nsH κ hκ).comp (Submodule.inclusion (finiteModes_le_maxDom (oscSymbol κ)))) :=
  essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds (oscSymbol κ)
      (oscSymbol_nonneg hκ) (nsH κ hκ) (1 / 2) (2 * κ ^ 2) (2 * κ + 4 * κ ^ 2)
      (nsH_symmetricOn hκ) (by positivity) (nsH_relative_bound hκ) (nsH_commForm_bound hκ)
