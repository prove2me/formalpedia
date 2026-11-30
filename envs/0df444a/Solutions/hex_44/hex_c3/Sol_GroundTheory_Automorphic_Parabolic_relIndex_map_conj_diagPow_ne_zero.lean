-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.relIndex_map_conj_diagPow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:18.876999+00:00
-- url     : https://prove2.me/submissions/6d66a57b-105b-40ed-86ef-4fe7fefa73f7

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_76.hex_55.Thm_GroundTheory_Automorphic_Parabolic_conj_diagPow_mem
import Theorems.hex_39.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_isCompact_inf_integralGL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_Automorphic_Parabolic_relIndex_ne_zero_of_isCompact_of_isOpen
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j) (hTt : ∀ i j k, T i j → T j k → T i k)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
  (hUc : IsClosed (U : Set (GL (Fin n) F)))
include hT hTt hU hUc
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (ν : Fin n → ℤ) :
    ((U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom).relIndex
      (U ⊓ integralGL F n) ≠ 0 := by
  set U₀ := U ⊓ integralGL F n
  set M := U₀.map (MulAut.conj (diagPow F n ν)).toMonoidHom
  set H := (integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom
  have hHo : IsOpen (H : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_map]
    exact (conjHomeomorph (diagPow F n ν)).isOpenMap _ (isOpen_integralGL F n)
  have h1 := relIndex_ne_zero_of_isCompact_of_isOpen (isCompact_inf_integralGL hT hTt hU hUc) hHo
  have hle : H ⊓ U ≤ M := by
    rintro g ⟨⟨k, hk, hkg⟩, hgU⟩
    refine ⟨(diagPow F n ν)⁻¹ * g * diagPow F n ν, Subgroup.mem_inf.2 ⟨conj_diagPow_mem hT hU ν hgU, ?_⟩, ?_⟩
    · have : (diagPow F n ν)⁻¹ * g * diagPow F n ν = k := by
        rw [← hkg]
        change (diagPow F n ν)⁻¹ * (diagPow F n ν * k * (diagPow F n ν)⁻¹) * diagPow F n ν = k
        group
      rw [this]
      exact hk
    · change diagPow F n ν * ((diagPow F n ν)⁻¹ * g * diagPow F n ν) * (diagPow F n ν)⁻¹ = g
      group
  have h2 : (H ⊓ U).relIndex U₀ = H.relIndex U₀ := by
    rw [Subgroup.relIndex, Subgroup.relIndex]
    congr 1
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, (Subgroup.mem_inf.1 x.2).1⟩⟩
  intro h0
  apply h1
  rw [← h2]
  exact Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left U₀ hle)
end GroundTheory.Automorphic.Parabolic
