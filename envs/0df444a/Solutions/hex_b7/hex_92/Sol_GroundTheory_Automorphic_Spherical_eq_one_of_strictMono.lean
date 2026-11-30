-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.eq_one_of_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:33:33.216965+00:00
-- url     : https://prove2.me/submissions/2ee5f202-05c7-45a0-af44-f761de5bb0d0

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) : τ = 1 := by
  have hinv : StrictMono τ.symm := by
    intro a b hab
    by_contra h
    rw [not_lt] at h
    have := hτ.monotone h
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hab (not_lt.2 this)
  ext i
  have h1 : i ≤ τ i := hτ.le_apply
  have h2 : i ≤ τ.symm i := hinv.le_apply
  have h3 : τ i ≤ i := by
    have := hτ.monotone h2
    rwa [Equiv.apply_symm_apply] at this
  simp [le_antisymm h3 h1]
end GroundTheory.Automorphic.Spherical
