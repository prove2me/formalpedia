-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.inlEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:39.472976+00:00
-- url     : https://prove2.me/submissions/29e5946c-f2b1-4d3b-9270-b57c61d7f802

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_be.hex_62.Thm_GlobalTheory_CrossOrbit_mem_range_inl_iff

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
theorem _root_.solution (φ : Γ →* MulAut G) (y : (inl : G →* G ⋊[φ] Γ).range) :
    (inlEquiv φ).symm y = (y : G ⋊[φ] Γ).left := by
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext
  have h := (mem_range_inl_iff φ y.1).1 y.2
  show y.1 = inl y.1.left
  exact SemidirectProduct.ext (by simp) (by simp [h])
end GlobalTheory.CrossOrbit
