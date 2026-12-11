-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dg_llPos_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T20:58:33.065998+00:00
-- url     : https://prove2.me/submissions/d338b5c6-a376-4fd3-92cc-d310699a4913

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_5e.hex_1a.Thm_Formalism_MainNotions_Proposition5Numerics_dg_llPos_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (j : ℤ) (l : ℕ) (hl : l < (Fr.LLset j).card) : llPos Fr j l ∈ Fr.LLset j := by
  rw [dg_llPos_eq j l hl]
  exact Finset.orderEmbOfFin_mem _ _ _
end Formalism.MainNotions.Proposition5Numerics
