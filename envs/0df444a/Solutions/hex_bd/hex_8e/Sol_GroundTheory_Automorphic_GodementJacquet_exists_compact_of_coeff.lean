-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_compact_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:56.553225+00:00
-- url     : https://prove2.me/submissions/ade82178-ae69-4940-8e70-30eea077fa86

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_25.hex_70.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_cartan
import Theorems.hex_f2.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_isCompact_leviIntegral
import Theorems.hex_a2.hex_03.Thm_GroundTheory_Automorphic_GodementJacquet_exists_cartan_of_coeff_ne_zero
import Theorems.hex_b3.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_sum_fiber_bounds
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_01.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockSize_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (hc : IsCuspidal σ) (w : W)
    {ℓ : Module.Dual ℂ W} (hℓ : ℓ ∈ smoothVectors (Representation.dual σ))
    (k K : Set.range β → ℤ) :
    ∃ C : Set (levi F n β), IsCompact C ∧ ∀ m : levi F n β, ℓ (σ m w) ≠ 0 →
      (∀ b, k b ≤ blockOrd F b m ∧ blockOrd F b m ≤ K b) → m ∈ C := by
  classical
  obtain ⟨N, hN⟩ := exists_cartan_of_coeff_ne_zero hσ hc w hℓ
  set L : ℤ := ∑ b, (|k b| + |K b|) + N with hL
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-L) L
  let C : Set (levi F n β) := ⋃ μ ∈ S, (fun p : levi F n β × levi F n β =>
      p.1 * ⟨Cartan.diagPow F n μ, diagPow_mem_levi μ⟩ * p.2) ''
        ((leviIntegral F n β : Set (levi F n β)) ×ˢ (leviIntegral F n β : Set (levi F n β)))
  refine ⟨C, S.finite_toSet.isCompact_biUnion fun μ _ =>
      (isCompact_leviIntegral.prod isCompact_leviIntegral).image
        ((continuous_fst.mul continuous_const).mul continuous_snd), fun m hm hbd => ?_⟩
  obtain ⟨μ, c, k₁, k₂, hk₁, hk₂, hmk, hc1, hc2⟩ := hN m hm
  have hμS : μ ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    set b := blockOf β i
    have hbo := blockOrd_cartan b hk₁ hk₂ hmk
    obtain ⟨hlo, hhi⟩ := sum_fiber_bounds hc1 hc2 (rfl : blockOf β i = b)
    rw [← hbo] at hlo hhi
    obtain ⟨hkb, hKb⟩ := hbd b
    have hpos : (1 : ℤ) ≤ blockSize β b := by exact_mod_cast blockSize_pos β b
    have hk : |k b| ≤ ∑ b, (|k b| + |K b|) := (le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun b => |k b| + |K b|) (fun b _ => by positivity)
        (Finset.mem_univ b))
    have hK : |K b| ≤ ∑ b, (|k b| + |K b|) := (le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun b => |k b| + |K b|) (fun b _ => by positivity)
        (Finset.mem_univ b))
    have h1 : c i ≤ |K b| := by
      rcases le_or_gt (c i) 0 with h | h
      · exact h.trans (abs_nonneg _)
      · nlinarith [le_abs_self (K b)]
    have h2 : -|k b| ≤ c i + N := by
      rcases le_or_gt 0 (c i + N) with h | h
      · exact (neg_nonpos.2 (abs_nonneg _)).trans h
      · nlinarith [neg_abs_le (k b)]
    constructor <;> linarith [(hc2 i).1, (hc2 i).2]
  refine Set.mem_biUnion hμS ⟨(⟨k₁, hk₁.1⟩, ⟨k₂, hk₂.1⟩), ⟨hk₁.2, hk₂.2⟩, Subtype.ext hmk.symm⟩
end GroundTheory.Automorphic.GodementJacquet
