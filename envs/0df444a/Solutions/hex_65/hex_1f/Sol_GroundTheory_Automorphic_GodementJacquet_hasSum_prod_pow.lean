-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.hasSum_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:18.063626+00:00
-- url     : https://prove2.me/submissions/d19156b6-dbe1-4aa6-a880-8f7020277b60

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_84.hex_85.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_prod_pow_real
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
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
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (m : ℕ) : ∀ {b : Fin m → ℂ}, (∀ i, ‖b i‖ < 1) →
    HasSum (fun l : Fin m → ℕ => ∏ i, b i ^ l i) (∏ i, (1 - b i)⁻¹) := by
  induction m with
  | zero =>
    intro b _
    have := hasSum_single (f := fun l : Fin 0 → ℕ => ∏ i, b i ^ l i) 0
      (fun b' hb' => absurd (Subsingleton.elim b' 0) hb')
    simpa using this
  | succ m ihm =>
    intro b h1
    have ih : HasSum (fun l : Fin m → ℕ => ∏ i : Fin m, b i.succ ^ l i) (∏ i : Fin m, (1 - b i.succ)⁻¹) :=
      ihm (fun i => h1 _)
    have hg : HasSum (fun k : ℕ => b 0 ^ k) (1 - b 0)⁻¹ := hasSum_geometric_of_norm_lt_one (h1 0)
    have hn1 : Summable fun k : ℕ => ‖b 0 ^ k‖ := by
      simpa [norm_pow] using (summable_geometric_of_lt_one (norm_nonneg _) (h1 0))
    have hn2 : Summable fun l : Fin m → ℕ => ‖∏ i : Fin m, b i.succ ^ l i‖ := by
      simpa [norm_prod, norm_pow] using (hasSum_prod_pow_real m (b := fun i => ‖b i.succ‖)
        (fun i => norm_nonneg _) (fun i => h1 _)).summable
    have hs : Summable fun x : ℕ × (Fin m → ℕ) => b 0 ^ x.1 * ∏ i : Fin m, b i.succ ^ x.2 i :=
      summable_mul_of_summable_norm (f := fun k : ℕ => b 0 ^ k)
        (g := fun l : Fin m → ℕ => ∏ i : Fin m, b i.succ ^ l i) hn1 hn2
    have hm := HasSum.mul hg ih hs
    have hfun : ((fun l : Fin (m + 1) → ℕ => ∏ i, b i ^ l i) ∘
        (Fin.consEquiv fun _ : Fin (m + 1) => ℕ)) =
        fun x : ℕ × (Fin m → ℕ) => b 0 ^ x.1 * ∏ i : Fin m, b i.succ ^ x.2 i := by
      funext x
      show ∏ i, b i ^ (Fin.cons x.1 x.2 : Fin (m + 1) → ℕ) i = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℕ).hasSum_iff, hfun, Fin.prod_univ_succ]
    exact hm
end GroundTheory.Automorphic.GodementJacquet
