-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_sub_mul_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:41.562131+00:00
-- url     : https://prove2.me/submissions/f1d46072-d3e0-42d0-82d5-c32a5cd4d1b3

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_00.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_exists_eq_zero_of_approx
import Theorems.hex_6a.hex_33.Thm_GroundTheory_LocalField_FormalGroup_mem_maximalIdeal_pow_iff
import Theorems.hex_f3.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_exists_residue_sub_mul_add_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
variable {π : A} (hπB : Irreducible (algebraMap A B π))
include hσ hπB
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution [IsAdicComplete (maximalIdeal B) B] (v c : B) {m : ℕ} {x₀ : B}
    (h₀ : σ x₀ - v * x₀ - c ∈ maximalIdeal B ^ m) :
    ∃ x, σ x - v * x = c ∧ x - x₀ ∈ maximalIdeal B ^ m := by
  set ϖ := algebraMap A B π
  have hσϖ : ∀ (n : ℕ) (t : B), σ (ϖ ^ n * t) = ϖ ^ n * σ t := by
    intro n t
    rw [map_mul, map_pow, AlgHom.commutes]
  obtain ⟨x, hx, hxm⟩ := exists_eq_zero_of_approx (maximalIdeal B) (fun x => σ x - v * x - c)
    (fun n x y hxy => by
      rw [mem_maximalIdeal_pow_iff hπB] at hxy ⊢
      obtain ⟨t, ht⟩ := hxy
      refine ⟨σ t - v * t, ?_⟩
      have : x = y + ϖ ^ n * t := by rw [← ht]; ring
      simp only [this, map_add, hσϖ]
      ring)
    (fun n x hx => by
      rw [mem_maximalIdeal_pow_iff hπB] at hx
      obtain ⟨w, hw⟩ := hx
      obtain ⟨z, hz⟩ := exists_residue_sub_mul_add_eq_zero σ hσ v w
      rw [residue_eq_zero_iff, hπB.maximalIdeal_eq, Ideal.mem_span_singleton] at hz
      obtain ⟨t, ht⟩ := hz
      refine ⟨x + ϖ ^ n * z, ?_, ?_⟩
      · rw [mem_maximalIdeal_pow_iff hπB]
        exact ⟨z, by ring⟩
      · rw [mem_maximalIdeal_pow_iff hπB]
        refine ⟨t, ?_⟩
        simp only [map_add, hσϖ]
        have e : σ x - v * x - c = ϖ ^ n * w := hw
        linear_combination e + ϖ ^ n * ht)
    h₀
  exact ⟨x, sub_eq_zero.1 (by simpa using hx), hxm⟩
end GroundTheory.LocalField.FormalGroup
