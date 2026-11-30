-- Prove2me | solution 1 for UpperTheory.KStar.Words.cc_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:00:06.519216+00:00
-- url     : https://prove2.me/submissions/458e8ddd-9122-4d12-a9ce-1888c08e2c6f

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}
namespace UpperTheory.KStar.Words
theorem _root_.solution : φ.cc ≠ 1 := by
  intro h
  have := congrArg (fun g : φ.GG => g.1.2) h
  simp [Frame.cc, c0] at this
end UpperTheory.KStar.Words
