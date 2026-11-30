-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.eq_zero_of_not_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:47:09.568154+00:00
-- url     : https://prove2.me/submissions/3b7ecf7b-2802-40d5-99a5-577a1f367397

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Theorems.hex_fe.hex_32.Thm_GroundTheory_Automorphic_Spherical_torusPow_mul_mul_neg_apply
import Theorems.hex_7e.hex_8f.Thm_GroundTheory_Automorphic_Spherical_exists_lt_succ_of_not_antitone
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ac.hex_c1.Thm_GroundTheory_Automorphic_Iwasawa_diagGL_mul_mul_inv_mem_unipotent
import Theorems.hex_2e.hex_8d.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent_inf_integralGL_iff
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_ce.hex_b9.Thm_GroundTheory_Automorphic_Spherical_zpow_mem_of_nonneg
import Theorems.hex_a2.hex_af.Thm_GroundTheory_Automorphic_Whittaker_psiN_rootElt
import Theorems.hex_f5.hex_fa.Thm_GroundTheory_Automorphic_Whittaker_rootElt_apply
import Theorems.hex_d8.hex_9f.Thm_GroundTheory_Automorphic_Whittaker_rootElt_mem_unipotent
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
omit [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ} (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1)
    {W : GL (Fin n) F → ℂ} (hWN : ∀ u ∈ unipotent F n, ∀ g, W (u * g) = Whittaker.psiN ψ₀ u * W g)
    (hWK : ∀ g, ∀ k ∈ integralGL F n, W (g * k) = W g) {μ : Fin n → ℤ} (hμ : ¬ Antitone μ) :
    W (torusPow F n μ) = 0 := by
  obtain ⟨i, j, hij, hlt⟩ := exists_lt_succ_of_not_antitone hμ
  obtain ⟨x, hx, hψx⟩ := hψ₁
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hij' : i < j := Fin.lt_def.2 (by omega)
  set u := Whittaker.rootElt i j x
  have huN : u ∈ unipotent F n := Whittaker.rootElt_mem_unipotent hij' x
  set k := torusPow F n (-μ) * u * torusPow F n (-(-μ))
  have hk : k ∈ integralGL F n := by
    have hkN : k ∈ unipotent F n := by
      show torusPow F n (-μ) * u * torusPow F n (-(-μ)) ∈ unipotent F n
      rw [neg_neg, show torusPow F n μ = (torusPow F n (-μ))⁻¹ by rw [torusPow_neg, inv_inv],
        torusPow]
      exact diagGL_mul_mul_inv_mem_unipotent F n huN _
    refine ((mem_unipotent_inf_integralGL_iff F n).2 ⟨hkN, fun a b => ?_⟩).2
    rw [show k = torusPow F n (-μ) * u * torusPow F n (-(-μ)) from rfl, torusPow_mul_mul_neg_apply,
      Whittaker.rootElt_apply hne]
    simp only [Pi.neg_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, if_neg (fun h => hne (h.1.trans h.2.symm)), sub_self, zpow_zero,
        add_zero, one_mul]
      exact Subring.one_mem _
    · rw [Matrix.one_apply_ne hab, zero_add]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [show -μ i - -μ j = (-μ i - -μ j - 1) + 1 by ring, zpow_add₀ (uniformizer_ne_zero F),
          zpow_one, mul_assoc]
        exact Subring.mul_mem _ (zpow_mem_of_nonneg (by linarith)) hx
      · rw [mul_zero]
        exact Subring.zero_mem _
  have heq : torusPow F n μ * k = u * torusPow F n μ := by
    simp only [k, neg_neg, torusPow_neg]
    group
  have h1 := hWK (torusPow F n μ) k hk
  rw [heq, hWN u huN, Whittaker.psiN_rootElt ψ₀ hne, if_pos hij] at h1
  have : (ψ₀ x - 1) * W (torusPow F n μ) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hψx)
end GroundTheory.Automorphic.Spherical
