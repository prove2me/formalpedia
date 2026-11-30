-- Prove2me | solution 1 for GlobalTheory.NormalApprox.loc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:42.742883+00:00
-- url     : https://prove2.me/submissions/bc753039-c098-4be2-b6a5-8792db6e6b01

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Theorems.hex_54.hex_ed.Thm_GlobalTheory_NormalApprox_norm_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution : Monotone (loc (T := T)) := by
  intro S S' h x ⟨s, hs, hsu, hsx⟩
  exact ⟨s, norm_mono h hs, hsu, norm_mono h hsx⟩
end GlobalTheory.NormalApprox
