-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_diagPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:12:54.804135+00:00
-- url     : https://prove2.me/submissions/c30f8b75-cc97-4f91-840f-9d7c58737fb3

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_b1.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_diagGL_mem_levi
import Theorems.hex_06.hex_ca.Thm_GroundTheory_Automorphic_Parabolic_exists_eq_mul_diagPow_mul_levi
import Theorems.hex_32.hex_71.Thm_GroundTheory_Automorphic_Parabolic_exists_unipotentCompactG_of_isCompact
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply
import Theorems.hex_be.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_leviProj_inv_mul_mem
import Theorems.hex_15.hex_13.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentCompactG
import Theorems.hex_86.hex_30.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_mem_blockUpper
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ δ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : ↥(levi F n γ ⊓ blockUpper F n δ)) :
    ∃ μ : Fin n → ℤ, ∀ {M : Type*} [CommMonoid M] (ψ : ↥(levi F n γ ⊓ blockUpper F n δ) →* M),
      (∀ k : ↥(levi F n γ ⊓ blockUpper F n δ), (k : GL (Fin n) F) ∈ integralGL F n → ψ k = 1) →
        ψ h = ψ ⟨Cartan.diagPow F n μ, diagPow_mem_levi_inf_blockUpper μ⟩ := by
  classical
  let H : Subgroup (GL (Fin n) F) := levi F n γ ⊓ blockUpper F n δ

  have hhδ : (h : GL (Fin n) F) ∈ blockUpper F n δ := h.2.2
  set ℓ : levi F n δ := leviProj F n δ ⟨h, hhδ⟩
  let ρ : Fin n → ℕ ×ₗ ℕ := fun i => toLex (γ i, δ i)
  have hℓρ : (ℓ : GL (Fin n) F) ∈ levi F n ρ := by
    rw [mem_levi]
    intro i j hij
    show ((leviProj F n δ ⟨h, hhδ⟩ : levi F n δ) : GL (Fin n) F) i j = 0
    rw [leviProj_apply]
    split_ifs with hδ
    · have hγ : γ i ≠ γ j := fun hγ => hij (by simp [ρ, hγ, hδ])
      exact (mem_levi.1 h.2.1) i j hγ
    · rfl
  have hρH : ∀ {g : GL (Fin n) F}, g ∈ levi F n ρ → g ∈ H := by
    intro g hg
    refine ⟨mem_levi.2 fun i j hij => (mem_levi.1 hg) i j fun e => hij ?_,
      levi_le_blockUpper (mem_levi.2 fun i j hij => (mem_levi.1 hg) i j fun e => hij ?_)⟩
    · have := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).1) e
      simpa [ρ] using this
    · have := congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) e
      simpa [ρ] using this
  obtain ⟨μ, k₁, hk₁, k₂, hk₂, hℓ⟩ := exists_eq_mul_diagPow_mul_levi hℓρ
  refine ⟨μ, fun {M} _ ψ hψ => ?_⟩

  set u := (ℓ : GL (Fin n) F)⁻¹ * h
  have hℓH : (ℓ : GL (Fin n) F) ∈ H := hρH hℓρ
  have huH : u ∈ H := H.mul_mem (H.inv_mem hℓH) h.2
  have huN : u ∈ unipotentRadical F n δ := by
    rw [show u = ((leviIncl ℓ)⁻¹ * ⟨h, hhδ⟩ : blockUpper F n δ) from rfl]
    exact leviProj_inv_mul_mem _
  obtain ⟨e, he⟩ := exists_unipotentCompactG_of_isCompact (γ := δ)
    (isCompact_singleton (x := u)) (by simpa using huN)
  set t := rankTorus F n δ e
  have htH : t ∈ H := ⟨diagGL_mem_levi _, rankTorus_mem_blockUpper e⟩
  have hk : t * u * t⁻¹ ∈ integralGL F n := (mem_unipotentCompactG.1 (he rfl)).2
  have hψu : ψ ⟨u, huH⟩ = 1 := by
    have hkH : t * u * t⁻¹ ∈ H := H.mul_mem (H.mul_mem htH huH) (H.inv_mem htH)
    have h1 := hψ ⟨t * u * t⁻¹, hkH⟩ hk
    have : (⟨u, huH⟩ : H) = ⟨t, htH⟩⁻¹ * ⟨t * u * t⁻¹, hkH⟩ * ⟨t, htH⟩ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
    rw [this, map_mul, map_mul, h1, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have hh : h = ⟨k₁, hρH hk₁.1⟩ * ⟨Cartan.diagPow F n μ, diagPow_mem_levi_inf_blockUpper μ⟩ *
      ⟨k₂, hρH hk₂.1⟩ * ⟨u, huH⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hℓ]
    simp [u]
  rw [hh, map_mul, map_mul, map_mul, hψu, hψ ⟨k₁, hρH hk₁.1⟩ hk₁.2, hψ ⟨k₂, hρH hk₂.1⟩ hk₂.2,
    one_mul, mul_one, mul_one]
end GroundTheory.Automorphic.Parabolic
