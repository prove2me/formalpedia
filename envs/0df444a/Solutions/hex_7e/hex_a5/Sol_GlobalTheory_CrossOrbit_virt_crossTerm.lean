-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.virt_crossTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:25.558064+00:00
-- url     : https://prove2.me/submissions/df1a186e-07f6-467f-b2de-e8f2e1e034e1

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_84.hex_08.Thm_GlobalTheory_BI_isChar_mem_virt_complex
import Theorems.hex_2a.hex_cc.Thm_GlobalTheory_BI_isChar_one
import Theorems.hex_08.hex_60.Thm_GlobalTheory_BI_virt_mul_comap_conj_ind_linear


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
namespace GlobalTheory.CrossOrbit
theorem _root_.solution {G Γ : Type} [Group G] [Group Γ] [Fintype Γ] [Finite G] (φ : Γ →* MulAut G)
    {a b : G → ℂ} (ha : a ∈ Virt ℂ ℂ G) (hb : b ∈ Virt ℂ ℂ G) (S : Finset Γ) :
    crossTerm φ a b S ∈ Virt ℂ ℂ G := by
  have hV := virt_mul_comap_conj_ind_linear G
  have heq : crossTerm φ a b S = ∏ t : Γ, (fun g => if t ∈ S then a (φ t⁻¹ g) else b (φ t⁻¹ g)) := by
    funext g; rw [Finset.prod_apply]; rfl
  rw [heq]
  refine Finset.prod_induction _ (· ∈ Virt ℂ ℂ G) (fun x y hx hy => hV.1 x hx y hy) ?_ ?_
  · exact isChar_mem_virt_complex (isChar_one ℂ ℂ G)
  · intro t _
    by_cases ht : t ∈ S
    · simp only [ht, if_true]; exact hV.2.1 a ha G (φ t⁻¹).toMonoidHom
    · simp only [ht, if_false]; exact hV.2.1 b hb G (φ t⁻¹).toMonoidHom
end GlobalTheory.CrossOrbit
