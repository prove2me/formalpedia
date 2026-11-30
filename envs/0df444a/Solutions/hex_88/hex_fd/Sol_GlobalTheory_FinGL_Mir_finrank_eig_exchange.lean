-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.finrank_eig_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:02:40.177669+00:00
-- url     : https://prove2.me/submissions/4cad958b-0d85-41c7-8ca1-15c58626b2a6

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_48.hex_cd.Thm_GlobalTheory_FinGL_Mir_finrank_eig_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V F : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Field F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution [FiniteDimensional ℂ V] [Finite G] [Fintype F] (τ : Representation ℂ G V) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) (D K K' : Subgroup G) (f l m : G → F) (hf : ∀ x ∈ D, ∀ y ∈ D, f (x * y) = f x + f y + l x * m y)
    (hl : ∀ x ∈ D, ∀ y ∈ D, l (x * y) = l x + l y) (hm : ∀ x ∈ D, ∀ y ∈ D, m (x * y) = m x + m y)
    (hK : ∀ x, x ∈ K ↔ x ∈ D ∧ m x = 0) (hK' : ∀ x, x ∈ K' ↔ x ∈ D ∧ l x = 0)
    (hs : ∀ t, ∃ x ∈ K, l x = t) (hs' : ∀ t, ∃ x ∈ K', m x = t) :
    finrank ℂ (eig τ K fun g => ψ (f g)) = finrank ℂ (eig τ K' fun g => ψ (f g)) := by
  have hconj : ∀ φ : G → F, (∀ x ∈ D, ∀ y ∈ D, φ (x * y) = φ x + φ y) → ∀ y ∈ D, ∀ u ∈ D, φ (y⁻¹ * u * y) = φ u := by
    intro φ h y hy u hu
    have h1 := h y hy _ (D.mul_mem (D.mul_mem (D.inv_mem hy) hu) hy)
    rw [show y * (y⁻¹ * u * y) = u * y by group, h u hu y hy] at h1
    linear_combination -h1
  have hfc : ∀ y ∈ D, ∀ u ∈ D, f (y⁻¹ * u * y) = f u + l u * m y - l y * m u := by
    intro y hy u hu
    have h1 := hf y hy _ (D.mul_mem (D.mul_mem (D.inv_mem hy) hu) hy)
    rw [show y * (y⁻¹ * u * y) = u * y by group, hf u hu y hy, hconj m hm y hy u hu] at h1
    linear_combination -h1
  have e1 := finrank_eig_half τ hψ K (K ⊓ K') f l
    (fun x hx y hy => by rw [hf x ((hK x).1 hx).1 y ((hK y).1 hy).1, ((hK y).1 hy).2, mul_zero, add_zero])
    (fun x hx y hy => hl x ((hK x).1 hx).1 y ((hK y).1 hy).1) hs
    (fun x => by rw [Subgroup.mem_inf, hK, hK']; tauto)
    (fun t => by
      obtain ⟨y, hy, e⟩ := hs' t
      obtain ⟨hy, hy0⟩ := (hK' y).1 hy
      refine ⟨y, fun u hu => ?_⟩
      obtain ⟨hu, hu0⟩ := (hK u).1 hu
      refine ⟨(hK _).2 ⟨D.mul_mem (D.mul_mem (D.inv_mem hy) hu) hy, by rw [hconj m hm y hy u hu, hu0]⟩,
        hconj l hl y hy u hu, ?_⟩
      rw [hfc y hy u hu, hu0, e]; ring)
  have e2 := finrank_eig_half τ hψ K' (K ⊓ K') f m
    (fun x hx y hy => by rw [hf x ((hK' x).1 hx).1 y ((hK' y).1 hy).1, ((hK' x).1 hx).2, zero_mul, add_zero])
    (fun x hx y hy => hm x ((hK' x).1 hx).1 y ((hK' y).1 hy).1) hs'
    (fun x => by rw [Subgroup.mem_inf, hK, hK']; tauto)
    (fun t => by
      obtain ⟨y, hy, e⟩ := hs (-t)
      obtain ⟨hy, hy0⟩ := (hK y).1 hy
      refine ⟨y, fun u hu => ?_⟩
      obtain ⟨hu, hu0⟩ := (hK' u).1 hu
      refine ⟨(hK' _).2 ⟨D.mul_mem (D.mul_mem (D.inv_mem hy) hu) hy, by rw [hconj l hl y hy u hu, hu0]⟩,
        hconj m hm y hy u hu, ?_⟩
      rw [hfc y hy u hu, hu0, e]; ring)
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (e1.symm.trans e2)
end GlobalTheory.FinGL.Mir
