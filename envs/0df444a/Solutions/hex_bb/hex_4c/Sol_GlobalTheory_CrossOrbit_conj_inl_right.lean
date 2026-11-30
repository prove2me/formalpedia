-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.conj_inl_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:06:13.700022+00:00
-- url     : https://prove2.me/submissions/8e87ac90-2991-483f-82c2-72c9370e54ba

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution (φ : Γ →* MulAut G) (x : G ⋊[φ] Γ) (g : G) :
    (x⁻¹ * inl g * x).right = 1 := by
  simp
end GlobalTheory.CrossOrbit
