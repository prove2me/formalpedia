-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wJ_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:17.683271+00:00
-- url     : https://prove2.me/submissions/5fe092e6-af74-4768-8804-89a4542c806e

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_a5.hex_f2.Thm_Formalism_MainNotions_flipTwoThree_wJ_eq
import Theorems.hex_81.hex_03.Thm_Formalism_MainNotions_flipTwoThree_wj_eq__8103c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (j : ℕ) (hj : j < D.R.m) :
    ((wJ D u τ j : ℚ) : ℝ) = wj D (j + 1) τ -
      ((D.R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((D.R.t : ℝ) + 1) / 2) := by
  rw [wJ_eq D u τ j hj, wj_eq D τ j hj]
  push_cast <;> ring
end Formalism.MainNotions.flipTwoThree
