-- Prove2me | solution 1 for GlobalTheory.NormSurjMod.normOnto_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:42.623467+00:00
-- url     : https://prove2.me/submissions/00577507-5857-4746-a063-babaee802a19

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
theorem _root_.solution (σ : R →+* R) (w : R) (hσ : ∀ a, σ (σ a) = a) (hw : w + σ w = 1) (I : Ideal R)
    (hI : ∀ a ∈ I, σ a ∈ I) (h : NormOnto σ I) : ∀ m, 1 ≤ m → NormOnto σ (I ^ m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using h
  | succ m hm ih =>
    rintro u hu ⟨v, hv⟩
    have hle : I ^ (m + 1) ≤ I ^ m := Ideal.pow_le_pow_right (Nat.le_succ m)
    have hIm : I ^ m ≤ I := Ideal.pow_le_self (by omega)
    obtain ⟨x, hx⟩ := ih u hu ⟨v, hle hv⟩
    have hv1 : u * v - 1 ∈ I := hIm (hle hv)
    obtain ⟨c, hc⟩ : ∃ c, c = u - x * σ x := ⟨_, rfl⟩
    have hcm : c ∈ I ^ m := by rw [hc, ← neg_sub]; exact (I ^ m).neg_mem hx
    have hσc : σ c = c := by rw [hc, map_sub, map_mul, hu, hσ, mul_comm]
    have h1 : x * σ x * v - 1 ∈ I := by
      have : x * σ x * v - 1 = (u * v - 1) - c * v := by rw [hc]; ring
      rw [this]; exact I.sub_mem hv1 (I.mul_mem_right v (hIm hcm))
    have h2 : σ x * x * σ v - 1 ∈ I := by
      have := hI _ h1
      rwa [map_sub, map_mul, map_mul, map_one, hσ] at this
    refine ⟨x + x * (w * v * c), ?_⟩
    have key : (x + x * (w * v * c)) * σ (x + x * (w * v * c)) - u =
        c * (w * (x * σ x * v - 1) + σ w * (σ x * x * σ v - 1)) + c * (c * (x * σ x * w * v * σ w * σ v)) := by
      rw [map_add, map_mul, map_mul, map_mul, hσc]
      linear_combination c * hw + hc
    rw [key, pow_succ]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hcm (I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)))
      (Ideal.mul_mem_mul hcm (I.mul_mem_right _ (hIm hcm)))
end GlobalTheory.NormSurjMod
