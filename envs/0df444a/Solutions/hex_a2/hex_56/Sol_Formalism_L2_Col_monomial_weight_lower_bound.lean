-- Prove2me | solution 1 for Formalism.L2.Col.monomial_weight_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:51.684383+00:00
-- url     : https://prove2.me/submissions/c7cfe04f-31aa-434d-838a-9c654354b9f7

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_6f.hex_04.Thm_Formalism_L2_Col_fock_norm_extremal_bound
import Theorems.hex_4e.hex_37.Thm_Formalism_L2_Col_factorial_prod_le_monomial
import Theorems.hex_74.hex_97.Thm_Formalism_L2_Col_extR_pos
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Col_fockN_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hC : HwNormBound) {κ : ℕ} (lam : ι → DomWeight (κ + 1)) (m : MonI lam) : monC lam ≤ monW lam m := by
  unfold monC monW
  have hE : extremalFockNormProduct lam ≤ (∏ τ, ∏ s, (((lam τ).natW s).factorial : ℝ)) * ∏ τ, (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) := by
    unfold extremalFockNormProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun τ _ => fockN_nonneg _) fun τ _ => fock_norm_extremal_bound hC (lam τ)
  have hM : (∏ τ, ∏ s, (((lam τ).natW s).factorial : ℝ)) ≤ ((κ : ℝ) + 1) ^ (∑ τ, dW (lam τ)) * (mfact m.1 : ℝ) := by
    exact_mod_cast factorial_prod_le_monomial lam m
  have hP : 0 < ∏ τ, (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) :=
    Finset.prod_pos fun τ _ => by positivity
  have hk : (0 : ℝ) < ((κ : ℝ) + 1) ^ (∑ τ, dW (lam τ)) := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hk hP) (extR_pos lam), one_mul]
  calc extremalFockNormProduct lam ≤ (∏ τ, ∏ s, (((lam τ).natW s).factorial : ℝ)) * ∏ τ, (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) := hE
    _ ≤ (((κ : ℝ) + 1) ^ (∑ τ, dW (lam τ)) * (mfact m.1 : ℝ)) * ∏ τ, (((lam τ).natW 0 : ℝ) + κ + 1) ^ ((κ + 1) * κ / 2) :=
        mul_le_mul_of_nonneg_right hM hP.le
    _ = _ := by ring
end Formalism.L2.Col
