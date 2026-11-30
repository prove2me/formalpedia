-- Prove2me | solution 1 for GlobalTheory.SpreadOut.exists_num_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:35.097351+00:00
-- url     : https://prove2.me/submissions/ce8f79b6-3c1b-4433-90ba-77632fdf7ff6

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.SpreadOut
namespace GlobalTheory.SpreadOut
theorem _root_.solution {T : Type} [CommRing T] (p : Ideal T) [p.IsPrime]
    (y : Localization.AtPrime p) :
    ∃ a s : T, s ∉ p ∧ algebraMap T _ s * y = algebraMap T _ a := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  exact ⟨a, s, s.2, IsLocalization.mk'_spec' _ a s⟩
end GlobalTheory.SpreadOut
