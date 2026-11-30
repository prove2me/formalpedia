-- Prove2me | solution 1 for GroundTheory.LocalField.charArtinConductor_inducedFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:18:40.675956+00:00
-- url     : https://prove2.me/submissions/2a042056-77a9-4abb-b719-4da8097fe2ae

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Theorems.hex_63.hex_56.Thm_GroundTheory_LocalField_artinCharacter_conj
import Theorems.hex_d5.hex_a5.Thm_GroundTheory_LocalField_artinCharacter_restrictScalars
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (M : IntermediateField K L)
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (ψ : (L ≃ₐ[M] L) → ℂ) :
    charArtinConductor K L (inducedFun ψ) =
      ((residueDegree K M * differentExponent K M : ℕ) : ℂ) * ψ 1 +
        residueDegree K M * charArtinConductor M L ψ := by
  classical
  have hG : (Nat.card (L ≃ₐ[K] L) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hH : (Nat.card (L ≃ₐ[M] L) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hinner : ∀ (t : L ≃ₐ[K] L) (h : L ≃ₐ[M] L), ∑ s : L ≃ₐ[K] L,
      (if h.restrictScalars K = t⁻¹ * s * t then ψ h else 0) * (artinCharacter K L s : ℂ) =
        ψ h * artinCharacter K L (h.restrictScalars K) := by
    intro t h
    have hiff : ∀ s : L ≃ₐ[K] L,
        (h.restrictScalars K = t⁻¹ * s * t) ↔ (s = t * h.restrictScalars K * t⁻¹) := by
      intro s
      constructor
      · rintro hs
        rw [hs]
        group
      · rintro rfl
        group
    simp_rw [ite_mul, zero_mul, hiff]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), artinCharacter_conj]
  have hpt : ∀ s : L ≃ₐ[K] L, inducedFun ψ s * (artinCharacter K L s : ℂ) =
      (Nat.card (L ≃ₐ[M] L) : ℂ)⁻¹ * ∑ t : L ≃ₐ[K] L, ∑ h : L ≃ₐ[M] L,
        (if h.restrictScalars K = t⁻¹ * s * t then ψ h else 0) * (artinCharacter K L s : ℂ) := by
    intro s
    rw [inducedFun, mul_assoc, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have hsum : ∑ s : L ≃ₐ[K] L, inducedFun ψ s * (artinCharacter K L s : ℂ) =
      (Nat.card (L ≃ₐ[M] L) : ℂ)⁻¹ * (Nat.card (L ≃ₐ[K] L) *
        ∑ h : L ≃ₐ[M] L, ψ h * artinCharacter K L (h.restrictScalars K)) := by
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    rw [Finset.sum_congr rfl fun t _ ↦ (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun h _ ↦ hinner t h)), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hres : ∑ h : L ≃ₐ[M] L, ψ h * (artinCharacter K L (h.restrictScalars K) : ℂ) =
      residueDegree K M * ∑ h : L ≃ₐ[M] L, ψ h * artinCharacter M L h +
        ψ 1 * ((Nat.card (L ≃ₐ[M] L) : ℂ) * (residueDegree K M * differentExponent K M : ℕ)) := by
    simp_rw [artinCharacter_restrictScalars, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [charArtinConductor, hsum, hres, charArtinConductor]
  field_simp
  ring
end GroundTheory.LocalField
