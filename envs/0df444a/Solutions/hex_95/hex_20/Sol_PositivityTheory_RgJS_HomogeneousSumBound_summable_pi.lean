-- Prove2me | solution 1 for PositivityTheory.RgJS.HomogeneousSumBound.summable_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:35:04.338561+00:00
-- url     : https://prove2.me/submissions/4ce3ba0b-0b06-491c-a8d7-e1369b17bf73

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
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
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound
namespace PositivityTheory.RgJS.HomogeneousSumBound
theorem _root_.solution (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g) :
    ∀ k : ℕ, Summable fun l : Fin k → ℕ => ∏ j, g (l j)
  | 0 => Summable.of_finite
  | k + 1 => by
      have ih := solution g hg0 hg k
      have hprod : Summable fun p : ℕ × (Fin k → ℕ) => g p.1 * ∏ j, g (p.2 j) := by
        refine summable_mul_of_summable_norm (f := g) (g := fun l : Fin k → ℕ => ∏ j, g (l j)) ?_ ?_
        · exact hg.congr fun k => (Real.norm_of_nonneg (hg0 k)).symm
        · exact ih.congr fun l => (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hg0 _)).symm
      refine (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).summable_iff.1 (hprod.congr fun p => ?_)
      simp [Fin.consEquiv, Fin.prod_univ_succ]
end PositivityTheory.RgJS.HomogeneousSumBound
