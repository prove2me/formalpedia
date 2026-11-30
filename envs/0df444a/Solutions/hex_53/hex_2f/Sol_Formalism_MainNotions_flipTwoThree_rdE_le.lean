-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.rdE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:21:36.632344+00:00
-- url     : https://prove2.me/submissions/765a8a60-53ea-49a0-8d7d-d7aba78d7ced

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
theorem _root_.solution {R : Ranks} (H : Host R) : H.rdE ≤ 2 * (R.n : ℝ) ^ 2 * Real.sqrt ((H.q : ℝ) * H.d) := by
  refine le_trans (factRd R H).2.1 ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h1 : (H.QS : ℝ) ≤ (R.n : ℝ) ^ 2 := by exact_mod_cast H.QS_le
  have h2 : (0 : ℝ) ≤ (R.n : ℝ) ^ 2 := by positivity
  linarith
end Formalism.MainNotions.flipTwoThree
