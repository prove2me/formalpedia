-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.zetaIntegral_sphericalCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:36.970296+00:00
-- url     : https://prove2.me/submissions/2dfd8e90-cae4-4720-9be2-f913f5c86960

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_a7.hex_a1.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_sum_antidiagonalTuple
import Theorems.hex_61.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_integralIndicator
import Theorems.hex_f4.hex_1d.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator
import Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_GodementJacquet_integral_shell_integralIndicator_of_neg
import Theorems.hex_ba.hex_44.Thm_GroundTheory_Automorphic_GodementJacquet_integral_mul_matrixCoeff_of_isSatakeParameter
import Theorems.hex_6d.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_qs_shift_pow_mul_sqrtQ
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_07.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_exists_integrable_zetaIntegral
import Theorems.hex_6a.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_exists_re_of_norm_qs_lt
import Theorems.hex_b4.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_integral_shell
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a7.hex_ee.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_integralHecke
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
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {z : Fin n → ℂˣ}
    (hz : IsSatakeParameter π μ z) {v₀ : V} (hv₀ : v₀ ∈ fixedVectors π (integralGL F n))
    {ℓ₀ : Module.Dual ℂ V} (hℓ₀s : ℓ₀ ∈ smoothVectors (Representation.dual π)) (hℓ₀ : ℓ₀ v₀ = 1) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → (∀ i, ‖(z i : ℂ) * qs F s‖ < 1) ∧
      zetaIntegral μ (integralIndicator F n) (matrixCoeff π v₀ ℓ₀) s =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * ∏ i, (1 - (z i : ℂ) * qs F s)⁻¹ := by
  obtain ⟨s₁, hint⟩ := exists_integrable_zetaIntegral hπ μ
  set ε : ℝ := (1 + ∑ i, ‖(z i : ℂ)‖)⁻¹ with hεdef
  have hpos : 0 < 1 + ∑ i, ‖(z i : ℂ)‖ := by positivity
  have hε : 0 < ε := inv_pos.2 hpos
  obtain ⟨s₂, hs₂⟩ := exists_re_of_norm_qs_lt (F := F) hε
  refine ⟨max s₁ s₂, fun s hs => ?_⟩
  have hzs : ∀ i, ‖(z i : ℂ) * qs F s‖ < 1 := fun i => by
    rw [norm_mul]
    have h1 : ‖qs F s‖ < ε := hs₂ s ((le_max_right _ _).trans_lt hs)
    have h2 : ‖(z i : ℂ)‖ ≤ ∑ j, ‖(z j : ℂ)‖ :=
      Finset.single_le_sum (f := fun j => ‖(z j : ℂ)‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    calc ‖(z i : ℂ)‖ * ‖qs F s‖ ≤ (∑ j, ‖(z j : ℂ)‖) * ε :=
          mul_le_mul h2 h1.le (norm_nonneg _) (by positivity)
      _ < (1 + ∑ j, ‖(z j : ℂ)‖) * ε := mul_lt_mul_of_pos_right (by linarith) hε
      _ = 1 := by rw [hεdef, mul_inv_cancel₀ hpos.ne']
  refine ⟨hzs, ?_⟩
  have hI := hint _ isSchwartzBruhat_integralIndicator v₀ ℓ₀ hℓ₀s s ((le_max_left _ _).trans_lt hs)
  have hsum := hasSum_integral_shell μ hI
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff fun k hk => by
    have hk' : k < 0 := by
      by_contra hc
      exact hk ⟨k.toNat, Int.toNat_of_nonneg (not_lt.1 hc)⟩
    exact integral_shell_integralIndicator_of_neg μ _ _ hk'] at hsum
  set c : ℂ := (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)
  have hterm : ∀ m : ℕ, ((fun k : ℤ => ∫ g in {g : GL (Fin n) F | ordDet g = k},
      integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v₀ ℓ₀ g *
        detPow g (s + ((n : ℂ) - 1) / 2) ∂μ) ∘ Nat.cast) m =
      c * ∑ l ∈ Finset.Nat.antidiagonalTuple n m, ∏ i, ((z i : ℂ) * qs F s) ^ l i := by
    intro m
    simp only [Function.comp_apply]
    rw [integral_shell_integralIndicator, integral_mul_matrixCoeff_of_isSatakeParameter hz hv₀,
      hℓ₀, mul_one, evalAt_satakeTransform_integralHecke]
    have hprod : ∀ l ∈ Finset.Nat.antidiagonalTuple n m,
        ∏ i, ((z i : ℂ) * qs F s) ^ l i = qs F s ^ m * ∏ i, (z i : ℂ) ^ l i := by
      intro l hl
      rw [← Finset.Nat.mem_antidiagonalTuple.1 hl]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, ← qs_shift_pow_mul_sqrtQ (n := n) s m]
    ring
  have hfun : ((fun k : ℤ => ∫ g in {g : GL (Fin n) F | ordDet g = k},
      integralIndicator F n (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v₀ ℓ₀ g *
        detPow g (s + ((n : ℂ) - 1) / 2) ∂μ) ∘ Nat.cast) = fun m : ℕ =>
      c * ∑ l ∈ Finset.Nat.antidiagonalTuple n m, ∏ i, ((z i : ℂ) * qs F s) ^ l i := funext hterm
  rw [hfun] at hsum
  rw [zetaIntegral]
  have hgen := (hasSum_sum_antidiagonalTuple hzs).mul_left c
  exact hsum.unique hgen
end GroundTheory.Automorphic.GodementJacquet
