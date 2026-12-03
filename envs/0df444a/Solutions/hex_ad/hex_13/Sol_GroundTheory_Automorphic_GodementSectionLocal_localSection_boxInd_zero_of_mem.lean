-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.localSection_boxInd_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:32.663743+00:00
-- url     : https://prove2.me/submissions/876c7973-18b9-42a2-8022-9bcab72a3cac

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_d0.hex_18.Thm_GroundTheory_Automorphic_GodementSectionLocal_continuous_mul_inv
import Theorems.hex_7d.hex_5e.Thm_GroundTheory_Automorphic_GodementSectionLocal_one_sub_mul_localSection_boxInd
import Theorems.hex_5c.hex_93.Thm_GroundTheory_Automorphic_GodementSectionLocal_apply_eq_one_of_isUnramified
import Theorems.hex_ba.hex_2b.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_shellInd_of_mem
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_e0.hex_86.Thm_GroundTheory_LocalField_isUnramifiedChar_iff
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_ab.hex_0b.Thm_GroundTheory_LocalField_one_sub_quasiChar_unifUnit_mul_qpow_ne_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution {χ₁ χ₂ : Fˣ →* ℂˣ} (h₁ : Continuous χ₁)
    (h₂ : Continuous χ₂) (hu₁ : IsUnramifiedChar χ₁) (hu₂ : IsUnramifiedChar χ₂) {s : ℂ}
    (hs : -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re) {k : GL (Fin 2) F}
    (hk : k ∈ GLnLocal.integralGL F 2) :
    localSection χ₁ χ₂ s (boxInd F 0) k = localLFactor (χ₁ * χ₂⁻¹) (2 * s) := by
  have hμ : IsUnramifiedChar (χ₁ * χ₂⁻¹) := by
    rw [isUnramifiedChar_iff]
    intro u hu
    simp [apply_eq_one_of_isUnramified hu₁ hu, apply_eq_one_of_isUnramified hu₂ hu]
  have hne : 1 - (((χ₁ * χ₂⁻¹) (unifUnit F) : ℂˣ) : ℂ) * (residueCard F : ℂ) ^ (-(2 * s)) ≠ 0 :=
    one_sub_quasiChar_unifUnit_mul_qpow_ne_zero (continuous_mul_inv h₁ h₂) (by simpa using hs)
  have h := congrFun (one_sub_mul_localSection_boxInd h₁ h₂ hs 0) k
  simp only [Pi.smul_apply, smul_eq_mul, zpow_zero, mul_one, one_mul,
    localSection_shellInd_of_mem hu₁ hu₂ s hk] at h
  rw [localLFactor_of_isUnramified hμ]
  exact eq_inv_of_mul_eq_one_right h
end GroundTheory.Automorphic.GodementSectionLocal
