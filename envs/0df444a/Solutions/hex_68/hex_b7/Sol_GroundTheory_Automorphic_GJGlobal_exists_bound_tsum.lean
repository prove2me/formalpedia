-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_bound_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:31:00.844648+00:00
-- url     : https://prove2.me/submissions/b2fc0030-176b-4cb3-8583-ad2bf5c116e1

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_c8.hex_91.Thm_GroundTheory_Automorphic_GJGlobal_exists_tsum_norm_le_siegel
import Theorems.hex_3b.hex_a4.Thm_GroundTheory_Automorphic_GJGlobal_summable_tsum_reindex
import Theorems.hex_50.hex_cd.Thm_GroundTheory_Automorphic_GJGlobal_exists_norm_le_of_mem_siegelSet
import Theorems.hex_9d.hex_43.Thm_GroundTheory_Automorphic_GJGlobal_max_one_centralScale_inv_pow
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ψ₁ ψ₂ : AdelicGLn.AdelicGL K n → ℂ}
    (h₁ : ψ₁ ∈ AutomorphicForm.cuspForms K n) (h₂ : ψ₂ ∈ AutomorphicForm.cuspForms K n) :
    ∃ C M : ℝ, 0 ≤ C ∧ ∀ x ∈ Reduction.normOneGL K n, ∀ y ∈ Reduction.normOneGL K n,
      ∀ t : {r : ℝ // 0 < r},
      Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ (((Reduction.centralSection K n t * x⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
      ‖ψ₂ x‖ * ‖ψ₁ y‖ * ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((Reduction.centralSection K n t *
        x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ C * (max 1 (t : ℝ)⁻¹) ^ M := by
  obtain ⟨ω, hω, hωB, t₀, ht₀, hsieg⟩ := Reduction.exists_siegelSet (K := K) n
  set M : ℕ := Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) + 1 with hM
  obtain ⟨C, hC, hbound⟩ := exists_tsum_norm_le_siegel hΦ hω t₀ (M := M) (by omega)
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_mem_siegelSet h₁ hω hωB ht₀ M
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_of_mem_siegelSet h₂ hω hωB ht₀ M
  refine ⟨max C₂ 0 * max C₁ 0 * C, (M : ℝ) * ((n * Module.finrank ℚ K : ℝ))⁻¹, by positivity,
    fun x hx y hy t => ?_⟩
  obtain ⟨γ₁, hγ₁⟩ := hsieg x
  obtain ⟨γ₂, hγ₂⟩ := hsieg y
  have hγ₁1 : AdelicGLn.diagonal K n γ₁ * x ∈ Reduction.normOneGL K n :=
    mul_mem (Reduction.rationalGL_le_normOneGL ⟨γ₁, rfl⟩) hx
  have hγ₂1 : AdelicGLn.diagonal K n γ₂ * y ∈ Reduction.normOneGL K n :=
    mul_mem (Reduction.rationalGL_le_normOneGL ⟨γ₂, rfl⟩) hy
  obtain ⟨hsum, hle⟩ := hbound _ hγ₁ _ hγ₂ t
  obtain ⟨hiff, heq⟩ := summable_tsum_reindex Φ t x y γ₁ γ₂
  refine ⟨hiff.1 hsum, ?_⟩
  rw [← heq, ← h₂.1.isLeftInvariant γ₁ x, ← h₁.1.isLeftInvariant γ₂ y,
    ← max_one_centralScale_inv_pow]
  set x' := AdelicGLn.diagonal K n γ₁ * x
  set y' := AdelicGLn.diagonal K n γ₂ * y
  have hx' := hC₂ x' hγ₁ hγ₁1
  have hy' := hC₁ y' hγ₂ hγ₂1
  have hhx := AutomorphicForm.height_pos x'
  have hhy := AutomorphicForm.height_pos y'
  set m := (max 1 (centralScale (K := K) n t)⁻¹) ^ M
  have hm0 : 0 ≤ m := pow_nonneg (zero_le_one.trans (le_max_left _ _)) M
  set T := ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((Reduction.centralSection K n t * x'⁻¹ :
    AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
      (y' : Matrix (Fin n) (Fin n) 𝔸[K]))‖
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => norm_nonneg _
  have hpx : ‖ψ₂ x'‖ ≤ max C₂ 0 * (AutomorphicForm.height x' ^ M)⁻¹ :=
    hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (pow_nonneg hhx.le _)))
  have hpy : ‖ψ₁ y'‖ ≤ max C₁ 0 * (AutomorphicForm.height y' ^ M)⁻¹ :=
    hy'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (pow_nonneg hhy.le _)))
  calc ‖ψ₂ x'‖ * ‖ψ₁ y'‖ * T
      ≤ (max C₂ 0 * (AutomorphicForm.height x' ^ M)⁻¹) *
          (max C₁ 0 * (AutomorphicForm.height y' ^ M)⁻¹) *
          (C * m * (AutomorphicForm.height x' * AutomorphicForm.height y') ^ M) :=
        mul_le_mul (mul_le_mul hpx hpy (norm_nonneg _) (by positivity)) hle hT0 (by positivity)
    _ = max C₂ 0 * max C₁ 0 * C * m := by
        rw [mul_pow]
        field_simp
end GroundTheory.Automorphic.GJGlobal
