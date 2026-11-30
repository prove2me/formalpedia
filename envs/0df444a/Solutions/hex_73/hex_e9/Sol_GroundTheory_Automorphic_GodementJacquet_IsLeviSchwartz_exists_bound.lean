-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsLeviSchwartz.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:29.622717+00:00
-- url     : https://prove2.me/submissions/4325f916-bdcd-4c80-be4f-2026869ba099

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_26.hex_25.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eq_pow_mul_iff
import Theorems.hex_15.hex_af.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_small
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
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
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsLeviSchwartz
theorem _root_.solution {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ) :
    ∃ C : ℝ, ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) → ‖Ψ X‖ ≤ C := by
  classical
  obtain ⟨r, A, hinv, hsupp⟩ := hΨ
  let bd : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F :=
    fun x i j => if β i = β j then x i j else 0
  have hbd : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) → bd X = X := by
    intro X hX
    funext i j
    by_cases h : β i = β j
    · simp [bd, h]
    · simp [bd, h, hX i j h]
  let φ : Matrix (Fin n) (Fin n) F → ℂ := fun x => Ψ (bd x)
  have hφ : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨⋂ i, ⋂ j, (fun y : Matrix (Fin n) (Fin n) F => y i j) ⁻¹'
        {a : F | (uniformizer F : F) ^ (-(r : ℤ)) * (a - x i j) ∈ 𝒪[F]},
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        (isOpen_small r _).preimage ((continuous_apply j).comp (continuous_apply i)), ?_,
      fun y hy => ?_⟩
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, sub_self, mul_zero]
      exact fun _ _ => (𝒪[F]).zero_mem
    · simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hy
      have : bd y = bd x + (bd y - bd x) := by abel
      show Ψ (bd y) = Ψ (bd x)
      rw [this]
      refine hinv _ _ (fun i j h => by simp [bd, h]) (fun i j h => ?_)
        fun i j => exists_eq_pow_mul_iff.2 ?_
      · show bd y i j - bd x i j = 0
        simp [bd, h]
      · show (uniformizer F : F) ^ (-(r : ℤ)) * (bd y i j - bd x i j) ∈ 𝒪[F]
        by_cases h : β i = β j
        · simpa [bd, h] using hy i j
        · simp [bd, h]
  let S : Set F := {a | (uniformizer F : F) ^ A * a ∈ 𝒪[F]}
  have hS : IsCompact S := by
    have h𝒪 : IsCompact (𝒪[F] : Set F) :=
      isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace 𝒪[F]))
    have : S = (fun a => ((uniformizer F : F) ^ A)⁻¹ * a) '' (𝒪[F] : Set F) := by
      ext a
      simp only [S, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro ha
        exact ⟨_, ha, by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Cartan.uniformizer_ne_zero F)), one_mul]⟩
      · rintro ⟨b, hb, rfl⟩
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Cartan.uniformizer_ne_zero F)), one_mul]
    rw [this]
    exact h𝒪.image (continuous_const.mul continuous_id)
  let K : Set (Matrix (Fin n) (Fin n) F) := Set.univ.pi fun _ => Set.univ.pi fun _ => S
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hS
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine ⟨max C 0, fun X hX => ?_⟩
  by_cases h0 : Ψ X = 0
  · rw [h0, norm_zero]
    exact le_max_right _ _
  · have hXK : X ∈ K :=
      Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => hsupp X hX h0 i j
    have := hC X hXK
    simp only [φ, hbd X hX] at this
    exact this.trans (le_max_left _ _)
end IsLeviSchwartz
end GroundTheory.Automorphic.GodementJacquet
