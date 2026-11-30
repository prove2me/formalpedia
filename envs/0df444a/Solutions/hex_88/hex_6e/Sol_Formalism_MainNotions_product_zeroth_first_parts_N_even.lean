-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.N_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:49.530745+00:00
-- url     : https://prove2.me/submissions/90f67576-1c0b-4579-9813-37a7c4d99f8f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution (R : Formalism.BasicNotions.Ranks) (j : ℕ) : Even (R.N j) := by
  unfold Formalism.BasicNotions.Ranks.N
  exact R.k_even.add (R.t_odd.add_one.mul_left j)
end Formalism.MainNotions.product_zeroth_first_parts
