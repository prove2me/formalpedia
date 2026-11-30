-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.rho_torusPow_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:49.851346+00:00
-- url     : https://prove2.me/submissions/e9ead27f-9540-47aa-b3b3-01693bc834a0

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_55.hex_81.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_rho_torusPow_one
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_10.hex_01.Thm_GroundTheory_Automorphic_Spherical_monomialChar_add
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
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
theorem _root_.solution (ρ : Representation ℂ (GL (Fin n) F) V) (v : V) (z : Fin n → ℂˣ)
    (h : Heig ρ v z) : ρ (torusPow F n (fun _ => -1)) v = monomialChar (fun _ => -1) z • v := by
  have hc : monomialChar (fun _ : Fin n => (1 : ℤ)) z * monomialChar (fun _ => -1) z = 1 := by
    rw [← monomialChar_add]
    have : ((fun _ : Fin n => (1 : ℤ)) + fun _ => -1) = 0 := by
      funext i
      simp
    rw [this, monomialChar_zero]
  have hneg : torusPow F n (fun _ => -1) = (torusPow F n (fun _ => 1))⁻¹ := by
    rw [← torusPow_neg]
    congr 1
  have e := rho_torusPow_one ρ v z h
  have e2 : ρ (torusPow F n (fun _ => 1)) (monomialChar (fun _ => -1) z • v) = v := by
    rw [map_smul, e, smul_smul, mul_comm, hc, one_smul]
  calc ρ (torusPow F n (fun _ => -1)) v
      = ρ (torusPow F n (fun _ => -1)) (ρ (torusPow F n (fun _ => 1)) (monomialChar (fun _ => -1) z • v)) := by
        rw [e2]
    _ = monomialChar (fun _ => -1) z • v := by
        rw [← Module.End.mul_apply, ← map_mul, hneg, inv_mul_cancel, map_one, Module.End.one_apply]
end PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
