-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.mk_gMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:47:51.73101+00:00
-- url     : https://prove2.me/submissions/8a4a4ebf-2e65-4102-a04d-07470028e65e

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_58.hex_a1.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_eq
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_1f.hex_9d.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_gMat
import Theorems.hex_ed.hex_41.Thm_GroundTheory_Automorphic_Spherical_lamS_injective
import Theorems.hex_ca.hex_f5.Thm_GroundTheory_Automorphic_Spherical_unipC_mem_unipotent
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
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution {S S' : Finset (Fin n)} {c : Pairs S → 𝓀[F]} {c' : Pairs S' → 𝓀[F]}
    (h : (QuotientGroup.mk (gMat S c) : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk (gMat S' c')) :
    S = S' := by
  have hk : (gMat S c)⁻¹ * gMat S' c' ∈ integralGL F n := QuotientGroup.eq.1 h
  have e : gMat S' c' = unipC S c * torusPow F n (lamS S) * ((gMat S c)⁻¹ * gMat S' c') := by
    simp only [gMat]
    group
  have := iwasawaExponent_eq F n (unipC_mem_unipotent S c) hk (l := lamS S)
  rw [← e, iwasawaExponent_gMat] at this
  exact lamS_injective this.symm
end GroundTheory.BlockD.SatakeBound
