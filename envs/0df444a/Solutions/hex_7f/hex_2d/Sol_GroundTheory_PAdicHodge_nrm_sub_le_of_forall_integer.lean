-- Prove2me | solution 1 for GroundTheory.PAdicHodge.nrm_sub_le_of_forall_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:51.529371+00:00
-- url     : https://prove2.me/submissions/beb76bba-7c21-4b53-8bf4-5f75758a7434

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_3b.hex_6f.Thm_GroundTheory_PAdicHodge_nrm_zpow
import Theorems.hex_63.hex_90.Thm_P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a
import Theorems.hex_c0.hex_5c.Thm_GroundTheory_PAdicHodge_mem_integer_iff_nrm_le_one
import Theorems.hex_88.hex_79.Thm_GroundTheory_PAdicHodge_unif_ne_zero
import Theorems.hex_aa.hex_74.Thm_GroundTheory_PAdicHodge_unifNrm_pos
import Theorems.hex_49.hex_a5.Thm_GroundTheory_PAdicHodge_unifNrm_lt_one
import Theorems.hex_e1.hex_75.Thm_GroundTheory_PAdicHodge_nrm_eq_unifNrm_zpow
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_ee.hex_bf.Thm_GroundTheory_PAdicHodge_Moves_zpow
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_11.hex_da.Thm_GroundTheory_PAdicHodge_nrm_div
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
variable {F} (σ : Gal(Ω/K)) (r : ℝ)
variable {σ r}
variable (F)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (i : ℕ)
    (h : ∀ y : F, nrm K (y : Ω) ≤ 1 → nrm K (σ y - y) ≤ unifNrm F ^ (i + 1)) (x : F) :
    nrm K (σ x - x) ≤ unifNrm F ^ i * nrm K (x : Ω) := by
  set ρF := unifNrm F
  have hρ0 : 0 ≤ ρF ^ i := pow_nonneg (unifNrm_pos F).le _
  rcases eq_or_ne x 0 with rfl | hx
  · simp

  have hϖ : Moves σ (ρF ^ i) ((unif F : F) : Ω) := by
    have h1 := h (unif F : F) (by
      rw [← mem_integer_iff_nrm_le_one]; exact (unif F).2)
    unfold Moves
    calc nrm K (σ ((unif F : F) : Ω) - ((unif F : F) : Ω)) ≤ ρF ^ (i + 1) := h1
      _ = ρF ^ i * ρF := pow_succ _ _

  set u : F := x / ((unif F : F)) ^ ord x
  have hϖ0 : ((unif F : F)) ≠ 0 := fun h' ↦ unif_ne_zero F (by rw [h']; rfl)
  have hu1 : nrm K (u : Ω) = 1 := by
    have e : (u : Ω) = (x : Ω) / ((unif F : F) : Ω) ^ ord x := by
      simp only [u, IntermediateField.coe_div]
      rw [coe_zpow']
    rw [e, nrm_div, nrm_zpow, nrm_eq_unifNrm_zpow F hx]
    exact div_self (zpow_pos (unifNrm_pos F) _).ne'
  have hu : Moves σ (ρF ^ i) (u : Ω) := by
    unfold Moves
    rw [hu1, mul_one]
    refine (h u hu1.le).trans ?_
    exact pow_le_pow_of_le_one (unifNrm_pos F).le (unifNrm_lt_one F).le (Nat.le_succ i)
  have hx' : (x : Ω) = ((unif F : F) : Ω) ^ ord x * (u : Ω) := by
    have : x = ((unif F : F)) ^ ord x * u := by
      simp only [u]; field_simp
    conv_lhs => rw [this]
    rw [IntermediateField.coe_mul, coe_zpow']
  have := (hϖ.zpow hρ0 (ord x)).mul hρ0 hu
  rw [← hx'] at this
  exact this
end GroundTheory.PAdicHodge
