-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_zero_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:01:34.526651+00:00
-- url     : https://prove2.me/submissions/312b7e01-e4a4-45b3-ab4d-dd41fed369e5

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : (0 : WithTop ℚ) < 1 := by
  first
    | exact WithTop.coe_lt_coe.2 zero_lt_one
    | exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
    | norm_num
    | simp
end Formalism.MainNotions.N.Ln34
