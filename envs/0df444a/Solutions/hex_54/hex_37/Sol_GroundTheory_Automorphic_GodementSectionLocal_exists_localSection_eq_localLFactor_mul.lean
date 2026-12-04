-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.exists_localSection_eq_localLFactor_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:41:44.792344+00:00
-- url     : https://prove2.me/submissions/e854a71a-1e5f-48df-ba98-4a8f3ed51fa2

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_d0.hex_18.Thm_GroundTheory_Automorphic_GodementSectionLocal_continuous_mul_inv
import Theorems.hex_35.hex_63.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_add
import Theorems.hex_68.hex_2c.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_smul
import Theorems.hex_6a.hex_6c.Thm_GroundTheory_Automorphic_GodementSectionLocal_exists_invariant_of_mem_schwartzBruhat2
import Theorems.hex_40.hex_d1.Thm_GroundTheory_Automorphic_GodementSectionLocal_boxInd_mem
import Theorems.hex_be.hex_82.Thm_GroundTheory_Automorphic_GodementSectionLocal_shellPiece_mem
import Theorems.hex_68.hex_65.Thm_GroundTheory_Automorphic_GodementSectionLocal_support_shellPiece_subset
import Theorems.hex_e8.hex_ea.Thm_GroundTheory_Automorphic_GodementSectionLocal_indicator_shellAt_eq
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_GodementSectionLocal_eq_sum_shells
import Theorems.hex_ce.hex_cb.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_finset_sum
import Theorems.hex_95.hex_82.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_dilate
import Theorems.hex_3a.hex_bb.Thm_GroundTheory_Automorphic_GodementSectionLocal_indicator_shellAt_mem
import Theorems.hex_7d.hex_5e.Thm_GroundTheory_Automorphic_GodementSectionLocal_one_sub_mul_localSection_boxInd
import Theorems.hex_01.hex_a9.Thm_GroundTheory_Automorphic_GodementSectionLocal_shellPiece_eq_smul_shellInd
import Theorems.hex_4a.hex_de.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_boxInd_of_not_isUnramified
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_98.hex_4a.Thm_GroundTheory_LocalField_evalQpow_C_mul_T
import Theorems.hex_da.hex_37.Thm_GroundTheory_LocalField_evalQpow_sub
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_ab.hex_0b.Thm_GroundTheory_LocalField_one_sub_quasiChar_unifUnit_mul_qpow_ne_zero
import Theorems.hex_75.hex_63.Thm_GroundTheory_LocalField_qpow_ne_zero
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
    (h₂ : Continuous χ₂) {Φ : (Fin 2 → F) → ℂ} (hΦ : Φ ∈ schwartzBruhat2 F) :
    ∃ (t : Finset ℤ) (Ψ : ℤ → (Fin 2 → F) → ℂ) (P : ℤ → LaurentPolynomial ℂ),
      (∀ m, Ψ m ∈ schwartzBruhat2 F ∧ Function.support (Ψ m) ⊆ shell F) ∧
      ∀ s : ℂ, -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re →
        localSection χ₁ χ₂ s Φ = localLFactor (χ₁ * χ₂⁻¹) (2 * s) •
          ∑ m ∈ t, evalQpow F (P m) (2 * s) • localSection χ₁ χ₂ s (Ψ m) := by
  obtain ⟨N, M, hMN, hinv, hsupp⟩ := exists_invariant_of_mem_schwartzBruhat2 hΦ
  set c : ℂ := (((χ₁ * χ₂⁻¹) (unifUnit F) : ℂˣ) : ℂ) with hc
  have hc0 : c ≠ 0 := Units.ne_zero _

  have hsum : ∀ s : ℂ, -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re →
      localSection χ₁ χ₂ s Φ = (∑ m ∈ Finset.Ico M N,
        (c ^ m * ((residueCard F : ℂ) ^ (-(2 * s))) ^ m) • localSection χ₁ χ₂ s (shellPiece Φ m)) +
        Φ 0 • localSection χ₁ χ₂ s (boxInd F N) := by
    intro s hs
    conv_lhs => rw [eq_sum_shells hMN hinv hsupp]
    rw [localSection_add h₁ h₂ hs (sum_mem fun m _ ↦ indicator_shellAt_mem hΦ m)
      (Submodule.smul_mem _ _ (boxInd_mem N)), localSection_finset_sum h₁ h₂ hs _
      (fun m _ ↦ indicator_shellAt_mem hΦ m), localSection_smul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [indicator_shellAt_eq, localSection_dilate]
  by_cases hμ : IsUnramifiedChar (χ₁ * χ₂⁻¹)
  · refine ⟨Finset.Ico M (N + 1), shellPiece Φ, fun m ↦ if m < N then
      LaurentPolynomial.C (c ^ m) * LaurentPolynomial.T m -
        LaurentPolynomial.C (c ^ (m + 1)) * LaurentPolynomial.T (m + 1)
      else LaurentPolynomial.C (c ^ N) * LaurentPolynomial.T N,
      fun m ↦ ⟨shellPiece_mem hΦ m, support_shellPiece_subset Φ m⟩, fun s hs ↦ ?_⟩
    set T : ℂ := (residueCard F : ℂ) ^ (-(2 * s)) with hT
    have hT0 : T ≠ 0 := qpow_ne_zero _
    have hne : 1 - c * T ≠ 0 :=
      one_sub_quasiChar_unifUnit_mul_qpow_ne_zero (continuous_mul_inv h₁ h₂) (by simpa using hs)
    have hL : localLFactor (χ₁ * χ₂⁻¹) (2 * s) = (1 - c * T)⁻¹ := localLFactor_of_isUnramified hμ _
    have hbox := one_sub_mul_localSection_boxInd h₁ h₂ hs N
    rw [← hc, ← hT] at hbox
    have hbox' : localSection χ₁ χ₂ s (boxInd F N) =
        ((1 - c * T)⁻¹ * (c ^ N * T ^ N)) • localSection χ₁ χ₂ s (shellInd F) := by
      rw [mul_smul, ← hbox, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hI : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsum s hs, hL, hI, Finset.sum_insert (by simp)]
    beta_reduce
    rw [if_neg (lt_irrefl N), evalQpow_C_mul_T,
      ← hT, shellPiece_eq_smul_shellInd hinv, localSection_smul, hbox', smul_add]
    conv_rhs => rw [add_comm]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m < N := (Finset.mem_Ico.1 hm).2
      rw [if_pos hmN, evalQpow_sub, evalQpow_C_mul_T, evalQpow_C_mul_T, ← hT, smul_smul]
      congr 1
      rw [zpow_add₀ hc0, zpow_add₀ hT0, zpow_one, zpow_one]
      field_simp
    · simp only [smul_smul]
      congr 1
      ring
  · refine ⟨Finset.Ico M N, shellPiece Φ,
      fun m ↦ LaurentPolynomial.C (c ^ m) * LaurentPolynomial.T m,
      fun m ↦ ⟨shellPiece_mem hΦ m, support_shellPiece_subset Φ m⟩, fun s hs ↦ ?_⟩
    rw [hsum s hs, localSection_boxInd_of_not_isUnramified χ₁ χ₂ hμ, smul_zero, add_zero,
      localLFactor_of_not_isUnramified hμ, one_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalQpow_C_mul_T]
end GroundTheory.Automorphic.GodementSectionLocal
