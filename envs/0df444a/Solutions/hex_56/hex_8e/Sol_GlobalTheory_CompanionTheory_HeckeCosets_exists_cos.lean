-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.exists_cos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:36.934492+00:00
-- url     : https://prove2.me/submissions/21e9ee14-c0ed-41fb-a8b4-9a444bcb6dac

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_CompanionTheory_HeckeCosets_mem_integer_iff
import Theorems.hex_4f.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_CompanionTheory_HeckeCosets_valuation_eq_one
import Theorems.hex_00.hex_60.Thm_GlobalTheory_CompanionTheory_HeckeCosets_dvd_or_unit
import Theorems.hex_01.hex_53.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_some_inv_mul
import Theorems.hex_cf.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_none_inv_mul
import Theorems.hex_72.hex_26.Thm_GlobalTheory_CompanionTheory_HeckeCosets_det_cos_inv_mul
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_of2
import Theorems.hex_ec.hex_8d.Thm_GroundTheory_Automorphic_Spherical_mem_integralGL_of_forall_mem
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) (M : GL (Fin 2) F)
    (hM : ∀ i j, M i j ∈ 𝒪[F]) (hd : ord (M : Matrix (Fin 2) (Fin 2) F).det = 1) :
    ∃ i : Option B, (cos ϖ (i.map Subtype.val))⁻¹ * M ∈ integralGL F 2 := by
  obtain ⟨hϖ1, hB, hu⟩ := hR
  have hp : (ϖ : F) ≠ 0 := ϖ.ne_zero
  have hdet0 : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
    have := M.isUnit.map (Matrix.detMonoidHom (n := Fin 2) (R := F))
    exact this.ne_zero
  have hDq : (ϖ : F)⁻¹ * (M : Matrix (Fin 2) (Fin 2) F).det ∈ 𝒪[F] := by
    rw [mem_integer_iff (mul_ne_zero (inv_ne_zero hp) hdet0), ord_mul (inv_ne_zero hp) hdet0,
      ord_inv' hp, hd, hϖ1]
    norm_num
  have hval : ∀ i, ValuativeRel.valuation F
      (((cos ϖ i)⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := fun i => by
    rw [det_cos_inv_mul]
    refine valuation_eq_one (mul_ne_zero (inv_ne_zero hp) hdet0) ?_
    rw [ord_mul (inv_ne_zero hp) hdet0, ord_inv' hp, hd, hϖ1]
    norm_num
  have hsome : ∀ β ∈ B, (ϖ : F)⁻¹ * (M 0 0 - β * M 1 0) ∈ 𝒪[F] →
      (ϖ : F)⁻¹ * (M 0 1 - β * M 1 1) ∈ 𝒪[F] →
      ∃ i : Option B, (cos ϖ (i.map Subtype.val))⁻¹ * M ∈ integralGL F 2 := fun β hβ h0 h1 => by
    refine ⟨some ⟨β, hβ⟩, Spherical.mem_integralGL_of_forall_mem (fun i j => ?_) (hval _)⟩
    change (((cos ϖ (some β))⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
    rw [cos_some_inv_mul]
    exact of2 h0 h1 (hM 1 0) (hM 1 1) i j
  by_cases hc : (ϖ : F)⁻¹ * M 1 0 ∈ 𝒪[F] ∧ (ϖ : F)⁻¹ * M 1 1 ∈ 𝒪[F]
  · refine ⟨none, Spherical.mem_integralGL_of_forall_mem (fun i j => ?_) (hval _)⟩
    change (((cos ϖ none)⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
    rw [cos_none_inv_mul]
    exact of2 (hM 0 0) (hM 0 1) hc.1 hc.2 i j
  have hor : (M 1 0 ≠ 0 ∧ (M 1 0)⁻¹ ∈ 𝒪[F]) ∨ (M 1 1 ≠ 0 ∧ (M 1 1)⁻¹ ∈ 𝒪[F]) := by
    rcases dvd_or_unit hp hϖ1 (hM 1 0) with h | h
    · rcases dvd_or_unit hp hϖ1 (hM 1 1) with h' | h'
      · exact absurd ⟨h, h'⟩ hc
      · exact Or.inr h'
    · exact Or.inl h
  rw [Matrix.det_fin_two] at hDq
  rcases hor with ⟨h0, hi⟩ | ⟨h0, hi⟩
  · obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := hu (M 0 0 * (M 1 0)⁻¹) (mul_mem (hM 0 0) hi)
    rw [Units.val_inv_eq_inv_val] at hβx
    refine hsome β hβ ?_ ?_
    · have e : (ϖ : F)⁻¹ * (M 0 0 - β * M 1 0) = ((ϖ : F)⁻¹ * (M 0 0 * (M 1 0)⁻¹ - β)) * M 1 0 := by
        field_simp
      rw [e]
      exact mul_mem hβx (hM 1 0)
    · have e : (ϖ : F)⁻¹ * (M 0 1 - β * M 1 1) =
          ((ϖ : F)⁻¹ * (M 0 0 * (M 1 0)⁻¹ - β)) * M 1 1 -
            ((ϖ : F)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * (M 1 0)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact sub_mem (mul_mem hβx (hM 1 1)) (mul_mem hDq hi)
  · obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := hu (M 0 1 * (M 1 1)⁻¹) (mul_mem (hM 0 1) hi)
    rw [Units.val_inv_eq_inv_val] at hβx
    refine hsome β hβ ?_ ?_
    · have e : (ϖ : F)⁻¹ * (M 0 0 - β * M 1 0) =
          ((ϖ : F)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * (M 1 1)⁻¹ +
            ((ϖ : F)⁻¹ * (M 0 1 * (M 1 1)⁻¹ - β)) * M 1 0 := by
        field_simp
        ring
      rw [e]
      exact add_mem (mul_mem hDq hi) (mul_mem hβx (hM 1 0))
    · have e : (ϖ : F)⁻¹ * (M 0 1 - β * M 1 1) = ((ϖ : F)⁻¹ * (M 0 1 * (M 1 1)⁻¹ - β)) * M 1 1 := by
        field_simp
      rw [e]
      exact mul_mem hβx (hM 1 1)
end GlobalTheory.CompanionTheory.HeckeCosets
