-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckePartial.differentiable_lf_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:39:48.593719+00:00
-- url     : https://prove2.me/submissions/c3db8a46-878c-4e27-b694-4ebdb468ff0f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial
namespace GlobalTheory.CompanionTheory.HeckePartial
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (μ : Fˣ →* ℂˣ) :
    Differentiable ℂ fun s => (localLFactor μ s)⁻¹ := by
  by_cases h : IsUnramifiedChar μ
  · have hq : (residueCard F : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (by have := one_lt_residueCard (K := F); omega)
    have : (fun s => (localLFactor μ s)⁻¹) =
        fun s : ℂ => 1 - ((μ (unifUnit F) : ℂˣ) : ℂ) * (residueCard F : ℂ) ^ (-s) := by
      funext s
      rw [localLFactor_of_isUnramified h, inv_inv]
    rw [this]
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.neg.const_cpow (Or.inl hq)))
  · have : (fun s => (localLFactor μ s)⁻¹) = fun _ : ℂ => (1 : ℂ) := by
      funext s
      rw [localLFactor_of_not_isUnramified h, inv_one]
    rw [this]
    exact differentiable_const _
end GlobalTheory.CompanionTheory.HeckePartial
