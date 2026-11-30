-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.zeroBlock_mul_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:15.175156+00:00
-- url     : https://prove2.me/submissions/4cce4122-a8b8-401c-86de-0809234bf508

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical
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
theorem _root_.solution {b : Set.range β} {i₀ : Fin n} (hi₀ : blockOf β i₀ = b)
    (m : levi F n β) {u : levi F n β}
    (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀})) :
    zeroBlock b (((m * u : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨hP, h1⟩ := mem_unipotentRadical.1 hu
  ext i j
  simp only [zeroBlock]
  split_ifs with hib
  · rfl
  · rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    have hrow : ∀ l, ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) l j =
        ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i l * (1 : Matrix (Fin n) (Fin n) F) l j := by
      intro l
      by_cases hl : β i = β l
      · have hli : l ≠ i₀ := by
          rintro rfl
          exact hib ((Subtype.ext hl : blockOf β i = blockOf β l).trans hi₀)
        have hγl : splitFun ({i₀} : Finset (Fin n)) l = 1 := by simp [splitFun, hli]
        congr 1
        by_cases hj : j = i₀
        · subst hj
          have hγj : splitFun ({j} : Finset (Fin n)) j = 0 := by simp [splitFun]
          rw [hP (by rw [hγj, hγl]; exact zero_lt_one), Matrix.one_apply_ne hli]
        · have hγj : splitFun ({i₀} : Finset (Fin n)) j = 1 := by simp [splitFun, hj]
          exact h1 l j (by rw [hγl, hγj])
      · rw [mem_levi.1 m.2 i l hl, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun l _ => hrow l, ← Matrix.mul_apply, Matrix.mul_one]
end GroundTheory.Automorphic.GodementJacquet
