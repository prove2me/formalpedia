-- Prove2me | solution 2 for Formalism.ZeroFreeDirichlet.characterModFour_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:52.557486+00:00
-- url     : https://prove2.me/submissions/ab2aa44a-880d-4c8f-8a2f-970f4bc2fa57

import Definitions.hex_29.hex_7e.Def_Formalism_LandauZeroFreeBounds_SameCharacterLFunctionOne
import Definitions.hex_22.hex_51.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_CharExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet
theorem solution (a : ZMod 4) :
    characterModFour a = ((ZMod.χ₄ a : ℤ) : ℂ) := by 
  rfl
