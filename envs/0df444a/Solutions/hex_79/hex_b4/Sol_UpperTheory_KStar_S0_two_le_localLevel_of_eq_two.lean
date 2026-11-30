-- Prove2me | solution 1 for UpperTheory.KStar.S0.two_le_localLevel_of_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:04:29.590826+00:00
-- url     : https://prove2.me/submissions/bbf4da89-0447-4e84-9025-a7fed7f829bb

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Theorems.hex_c1.hex_19.Thm_UpperTheory_KStar_S0_two_le_factorization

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
theorem _root_.solution (h : N.l i = 2) : 2 ≤ N.s0 i := by rw [N.restNLevelExponent_of_two i h]; exact two_le_factorization H
end UpperTheory.KStar.S0
