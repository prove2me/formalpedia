-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.ind_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:59.275463+00:00
-- url     : https://prove2.me/submissions/a3490d66-ce72-4f23-985d-08b390064e15

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_be.hex_62.Thm_GlobalTheory_CrossOrbit_mem_range_inl_iff
import Theorems.hex_f6.hex_30.Thm_GlobalTheory_CrossOrbit_conj_inl_left
import Theorems.hex_bb.hex_4c.Thm_GlobalTheory_CrossOrbit_conj_inl_right
import Theorems.hex_a2.hex_eb.Thm_GlobalTheory_CrossOrbit_inlEquiv_symm_apply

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
theorem _root_.solution (φ : Γ →* MulAut G) [Fintype G] [Fintype Γ] (c : G → ℂ)
    (hc : ∀ g x : G, c (x⁻¹ * g * x) = c g) (g : G) :
    ind (inl : G →* G ⋊[φ] Γ).range (fun n => c ((inlEquiv φ).symm n)) (inl g) =
      ∑ u : Γ, c (φ u⁻¹ g) := by
  letI : Fintype (G ⋊[φ] Γ) := Fintype.ofEquiv _ (sdEquiv φ).symm
  unfold ind
  have hterm : ∀ x : G ⋊[φ] Γ, ext0 (inl : G →* G ⋊[φ] Γ).range (fun n => c ((inlEquiv φ).symm n))
      (x⁻¹ * inl g * x) = c (φ x.right⁻¹ g) := by
    intro x
    unfold ext0
    rw [dif_pos ((mem_range_inl_iff φ _).2 (conj_inl_right φ x g))]
    dsimp only
    rw [inlEquiv_symm_apply]
    show c ((x⁻¹ * inl g * x).left) = _
    rw [conj_inl_left]
    exact hc _ _
  simp only [hterm]
  rw [finsum_eq_sum_of_fintype, ← (sdEquiv φ).symm.sum_comp, Fintype.sum_prod_type]
  have hr : ∀ (h : G) (u : Γ), ((sdEquiv φ).symm (h, u)).right = u := fun _ _ => rfl
  simp only [hr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : Nat.card (inl : G →* G ⋊[φ] Γ).range = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_congr (inlEquiv φ).toEquiv).symm
  rw [hN]
  have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
end GlobalTheory.CrossOrbit
