-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertRw.rW_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:49.753186+00:00
-- url     : https://prove2.me/submissions/580beda9-d700-4b14-9325-84c8bec73915

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Theorems.hex_a9.hex_b8.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_nsg_norm
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_nsg_inv
import Theorems.hex_ef.hex_b8.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_integral_subst
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E)
namespace GlobalTheory.CompanionTheory.SphTheta.InertRw
theorem _root_.solution (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → nsg E (x * y) = nsg E x * nsg E y)
    (hs : ∀ x : F, x ≠ 0 → nsg E x * nsg E x = 1) (hn1 : nsg E (-1 : F) = 1)
    (a b c d : F) (hc : c ≠ 0) (t : Eˣ) :
    rW χ σ μ 1 (a / Algebra.norm F (t : E)) b (c / Algebra.norm F (t : E)) d
        (fun x => intInd (x * (t : E))) 1
      = nsg E c * (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) * ((χ (a / c) : ℂ) *
        ∫ u : E, (χ (d / c * Algebra.norm F u
          - Algebra.trace F E (conj F E (t : E) * algebraMap F E c⁻¹ * u)) : ℂ) * intInd u ∂μ) := by
  have hD : Algebra.norm F (t : E) ≠ 0 := Algebra.norm_ne_zero_iff.2 t.ne_zero
  have hC : c / Algebra.norm F (t : E) ≠ 0 := div_ne_zero hc hD
  have hnsg : nsg E (-(c / Algebra.norm F (t : E))) = nsg E c := by
    have h : -(c / Algebra.norm F (t : E)) = (-1) * (c * (Algebra.norm F (t : E))⁻¹) := by ring
    rw [h, hm _ _ (by norm_num) (mul_ne_zero hc (inv_ne_zero hD)), hm _ _ hc (inv_ne_zero hD), hn1,
      nsg_inv hm hs hD, nsg_norm, one_mul, mul_one]
  have hDr : (modulus (Algebra.norm F (t : E)) : ℝ) ≠ 0 := by
    exact_mod_cast modulus_ne_zero hD
  have hcr : (modulus c : ℝ) ≠ 0 := by exact_mod_cast modulus_ne_zero hc
  have hconst : (((modulus (c / Algebra.norm F (t : E)) : ℝ)⁻¹ : ℝ) : ℂ)
      * (((modulus (t : E) : ℝ)⁻¹ : ℝ) : ℂ) = (((modulus c : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← modulus_norm (K := F) (t : E), div_eq_mul_inv, modulus_mul, modulus_inv]
    push_cast
    field_simp
  unfold rW
  rw [if_neg hC]
  beta_reduce
  rw [integral_subst μ χ σ a c d hc t, hnsg, one_mul]
  linear_combination (nsg E c * ((χ (a / c) : ℂ) *
        ∫ u : E, (χ (d / c * Algebra.norm F u
          - Algebra.trace F E (conj F E (t : E) * algebraMap F E c⁻¹ * u)) : ℂ) * intInd u ∂μ)) * hconst
end GlobalTheory.CompanionTheory.SphTheta.InertRw
