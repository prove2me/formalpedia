-- Prove2me | solution 1 for UpperTheory.KStar.Words.placeOf_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:32:48.279269+00:00
-- url     : https://prove2.me/submissions/87c2c806-2079-49a6-9088-1946914473f2

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_cc.hex_fd.Thm_UpperTheory_KStar_Words_cc_mul_cc
import Theorems.hex_f5.hex_92.Thm_UpperTheory_KStar_Words_placeOf_cc_mul
import Theorems.hex_a7.hex_0f.Thm_Formalism_HC_Frame_cc_mul_cc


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
theorem _root_.solution (x y : φ.GG) : Frame.placeOf x = Frame.placeOf y ↔ x = y ∨ x = φ.cc * y := by
  constructor
  · intro hxy
    unfold Frame.placeOf at hxy
    split_ifs at hxy with hx hy hy
    · exact Or.inl hxy
    · exact Or.inr hxy
    · right
      rw [← hxy, ← mul_assoc, cc_mul_cc, one_mul]
    · exact Or.inl (mul_left_cancel hxy)
  · rintro (rfl | rfl)
    · rfl
    · exact placeOf_cc_mul y
end UpperTheory.KStar.Words
