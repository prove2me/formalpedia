-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.epsilon_bound_M_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:33:18.529156+00:00
-- url     : https://prove2.me/submissions/013776fe-88c6-4751-bf43-2179b4212bc1

import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
import Theorems.hex_b9.hex_a5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_eps_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (Sr Yr Y κ lg CM : ℝ) (hCM : 1 ≤ CM) (hY : 1 ≤ Y) (hYr : 0 < Yr) (hS0 : 0 ≤ Sr) (hSY : Sr / Yr ≤ 7 / Y)
    (hκ : 0 < κ) (hlg : 0 ≤ lg) (hlk : 24 * lg ≤ κ) :
    2 * Sr / Yr + (2 * κ + 2 * Sr * lg / Yr) / (Y * κ) ≤ (30 + CM) / Y := by
  refine (eps_num Sr Yr Y κ lg 2 hY hYr hS0 hSY hκ hlg hlk).trans ?_
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith
end Formalism.MainNotions.G.SymmetricFormBlocks
