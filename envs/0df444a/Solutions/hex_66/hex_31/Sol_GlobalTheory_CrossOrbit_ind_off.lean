-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.ind_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:35.833303+00:00
-- url     : https://prove2.me/submissions/4bf48238-ba2a-43c2-bd2d-cd3b06a53b7c

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_be.hex_62.Thm_GlobalTheory_CrossOrbit_mem_range_inl_iff
import Theorems.hex_3a.hex_0a.Thm_GlobalTheory_CrossOrbit_conj_off_right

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
theorem _root_.solution (φ : Γ →* MulAut G) (ψ : (inl : G →* G ⋊[φ] Γ).range → ℂ) (δ : G) {s : Γ} (hs : s ≠ 1) :
    ind (inl : G →* G ⋊[φ] Γ).range ψ (inl δ * inr s) = 0 := by
  unfold ind
  have : ∀ x : G ⋊[φ] Γ, ext0 (inl : G →* G ⋊[φ] Γ).range ψ (x⁻¹ * (inl δ * inr s) * x) = 0 := by
    intro x
    unfold ext0
    rw [dif_neg]
    rw [mem_range_inl_iff, conj_off_right]
    intro h
    apply hs
    have := congrArg (fun y => x.right * y * x.right⁻¹) h
    simpa [mul_assoc] using this
  simp [this]
end GlobalTheory.CrossOrbit
