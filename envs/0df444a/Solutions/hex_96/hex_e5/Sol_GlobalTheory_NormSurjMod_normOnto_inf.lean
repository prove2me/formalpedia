-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.normOnto_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:38.593368+00:00
-- url     : https://prove2.me/submissions/ebcb7a53-0a4b-41a5-8442-c8993488e37f

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]
namespace GlobalTheory.NormSurjMod
theorem _root_.solution (σ : R →+* R) (I J : Ideal R) (hI : ∀ a ∈ I, σ a ∈ I) (hJ : ∀ a ∈ J, σ a ∈ J)
    (hIJ : I ⊔ J = ⊤) (h1 : NormOnto σ I) (h2 : NormOnto σ J) : NormOnto σ (I ⊓ J) := by
  rintro u hu ⟨v, hv⟩
  obtain ⟨x1, hx1⟩ := h1 u hu ⟨v, (Ideal.mem_inf.1 hv).1⟩
  obtain ⟨x2, hx2⟩ := h2 u hu ⟨v, (Ideal.mem_inf.1 hv).2⟩
  have h1m : (1 : R) ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1m
  refine ⟨f * x1 + e * x2, Ideal.mem_inf.2 ⟨?_, ?_⟩⟩
  · have hd : f * x1 + e * x2 - x1 ∈ I := by
      have : f * x1 + e * x2 - x1 = e * (x2 - x1) := by linear_combination x1 * hef
      rw [this]; exact I.mul_mem_right _ he
    have hd' : σ (f * x1 + e * x2) - σ x1 ∈ I := by rw [← map_sub]; exact hI _ hd
    have : (f * x1 + e * x2) * σ (f * x1 + e * x2) - u = (f * x1 + e * x2 - x1) * σ (f * x1 + e * x2) +
        x1 * (σ (f * x1 + e * x2) - σ x1) + (x1 * σ x1 - u) := by ring
    rw [this]; exact I.add_mem (I.add_mem (I.mul_mem_right _ hd) (I.mul_mem_left _ hd')) hx1
  · have hd : f * x1 + e * x2 - x2 ∈ J := by
      have : f * x1 + e * x2 - x2 = f * (x1 - x2) := by linear_combination x2 * hef
      rw [this]; exact J.mul_mem_right _ hf
    have hd' : σ (f * x1 + e * x2) - σ x2 ∈ J := by rw [← map_sub]; exact hJ _ hd
    have : (f * x1 + e * x2) * σ (f * x1 + e * x2) - u = (f * x1 + e * x2 - x2) * σ (f * x1 + e * x2) +
        x2 * (σ (f * x1 + e * x2) - σ x2) + (x2 * σ x2 - u) := by ring
    rw [this]; exact J.add_mem (J.add_mem (J.mul_mem_right _ hd) (J.mul_mem_left _ hd')) hx2
end GlobalTheory.NormSurjMod
