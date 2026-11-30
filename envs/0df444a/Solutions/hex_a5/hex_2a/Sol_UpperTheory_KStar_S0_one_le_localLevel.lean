-- Prove2me | solution 1 for UpperTheory.KStar.S0.one_le_localLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:43:31.824384+00:00
-- url     : https://prove2.me/submissions/3e175a52-5894-42f3-a00c-43e485462dd0

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Theorems.hex_42.hex_06.Thm_UpperTheory_KStar_S0_localLevel_eq_max_one_factorization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.KStar UpperTheory.KStar.S0
open Formalism.BasicNotions
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
namespace UpperTheory.KStar.S0
theorem _root_.solution : 1 ≤ N.s0 i := by rw [localLevel_eq_max_one_factorization]; exact le_max_left _ _
end UpperTheory.KStar.S0
