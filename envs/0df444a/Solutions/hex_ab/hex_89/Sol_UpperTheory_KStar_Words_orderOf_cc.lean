-- Prove2me | solution 1 for UpperTheory.KStar.Words.orderOf_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:41:01.569065+00:00
-- url     : https://prove2.me/submissions/925f3bff-ebeb-4529-99dc-b789b33a1d1c

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_cc.hex_fd.Thm_UpperTheory_KStar_Words_cc_mul_cc
import Theorems.hex_ac.hex_08.Thm_UpperTheory_KStar_Words_cc_ne_one
import Theorems.hex_a7.hex_0f.Thm_Formalism_HC_Frame_cc_mul_cc
import Theorems.hex_00.hex_14.Thm_Formalism_HC_Frame_cc_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}
namespace UpperTheory.KStar.Words
theorem _root_.solution : orderOf φ.cc = 2 := orderOf_eq_prime (by rw [pow_two, cc_mul_cc]) cc_ne_one
end UpperTheory.KStar.Words
