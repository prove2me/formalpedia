-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.one_sub_mul_localSection_boxInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:00:29.281234+00:00
-- url     : https://prove2.me/submissions/d2cdb7d8-eb9a-4fbc-8f36-1c9286b4fbab

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_35.hex_63.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_add
import Theorems.hex_ce.hex_26.Thm_GroundTheory_Automorphic_GodementSectionLocal_isClopen_shellAt
import Theorems.hex_77.hex_40.Thm_GroundTheory_Automorphic_GodementSectionLocal_indicator_mem_schwartzBruhat2
import Theorems.hex_40.hex_d1.Thm_GroundTheory_Automorphic_GodementSectionLocal_boxInd_mem
import Theorems.hex_95.hex_82.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_dilate
import Theorems.hex_b7.hex_c3.Thm_GroundTheory_Automorphic_GodementSectionLocal_boxInd_succ
import Theorems.hex_61.hex_a7.Thm_GroundTheory_Automorphic_GodementSectionLocal_boxInd_eq_add
import Theorems.hex_e9.hex_79.Thm_GroundTheory_Automorphic_GodementSectionLocal_indicator_shellAt_one
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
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
    (h₂ : Continuous χ₂) {s : ℂ} (hs : -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re) (N : ℤ) :
    (1 - (((χ₁ * χ₂⁻¹) (unifUnit F) : ℂˣ) : ℂ) * (residueCard F : ℂ) ^ (-(2 * s))) •
        localSection χ₁ χ₂ s (boxInd F N) =
      ((((χ₁ * χ₂⁻¹) (unifUnit F) : ℂˣ) : ℂ) ^ N * ((residueCard F : ℂ) ^ (-(2 * s))) ^ N) •
        localSection χ₁ χ₂ s (shellInd F) := by
  have hsplit := congrArg (localSection χ₁ χ₂ s) (boxInd_eq_add (F := F) N)
  rw [localSection_add h₁ h₂ hs (boxInd_mem _) (indicator_mem_schwartzBruhat2 (f := 1)
    (isClopen_shellAt N) (fun _ hx ↦ hx.1) (IsLocallyConstant.const 1))] at hsplit
  rw [boxInd_succ, localSection_dilate, indicator_shellAt_one, localSection_dilate] at hsplit
  simp only [zpow_one] at hsplit
  rw [sub_smul, one_smul]
  nth_rewrite 1 [hsplit]
  abel
end GroundTheory.Automorphic.GodementSectionLocal
