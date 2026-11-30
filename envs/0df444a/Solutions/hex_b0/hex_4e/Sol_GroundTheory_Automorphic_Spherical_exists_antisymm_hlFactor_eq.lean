-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_antisymm_hlFactor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:27.483762+00:00
-- url     : https://prove2.me/submissions/d1d3f91e-9e50-4953-9805-f9b5104658e2

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_13.hex_0f.Thm_GroundTheory_Automorphic_Spherical_exists_alternant_eq_smul
import Theorems.hex_e7.hex_cf.Thm_GroundTheory_Automorphic_Spherical_coeff_hlFactor_ne_zero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm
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
theorem _root_.solution (t : ℂ) :
    ∃ c : ℂ, antisymm n (hlFactor n t) = c • alternant (staircase n) := by
  classical
  have key : ∀ ν ∈ (hlFactor n t).coeff.support, ∃ c : ℂ,
      antisymm n (single ν ((hlFactor n t).coeff ν)) = c • alternant (staircase n) := by
    intro ν hν
    have hb := coeff_hlFactor_ne_zero t (Finsupp.mem_support_iff.1 hν)
    obtain ⟨c, hc⟩ := exists_alternant_eq_smul (fun i => (hb i).1) (fun i => (hb i).2)
    refine ⟨(hlFactor n t).coeff ν * c, ?_⟩
    have : (single ν ((hlFactor n t).coeff ν) : LaurentRing n) =
        (hlFactor n t).coeff ν • monomial ν := by
      simp [monomial, smul_single']
    rw [this, map_smul, ← alternant, hc, smul_smul]
  choose c hc using key
  refine ⟨∑ ν ∈ (hlFactor n t).coeff.support.attach, c ν.1 ν.2, ?_⟩
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (hlFactor n t)]
  rw [Finsupp.sum, map_sum, Finset.sum_smul, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun ν _ => hc ν.1 ν.2
end GroundTheory.Automorphic.Spherical
