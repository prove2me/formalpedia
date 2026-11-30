-- Prove2me | solution 1 for UpperTheory.KStar.Words.placeOf_letter_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:53.733324+00:00
-- url     : https://prove2.me/submissions/bcddd6a0-9f06-43db-a776-0e3700cf7954

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_7e.hex_ed.Thm_UpperTheory_KStar_Words_placeOf_eq_iff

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
theorem _root_.solution (τ g : φ.GG) (a b : ℕ) :
    Frame.placeOf (τ * g ^ a) = Frame.placeOf (τ * g ^ b) ↔ g ^ a = g ^ b ∨ g ^ a = φ.cc * g ^ b := by
  rw [placeOf_eq_iff, mul_left_comm φ.cc τ, mul_left_cancel_iff, mul_left_cancel_iff]
end UpperTheory.KStar.Words
