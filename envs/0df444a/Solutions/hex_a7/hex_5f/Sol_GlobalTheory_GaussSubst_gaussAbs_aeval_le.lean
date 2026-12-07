-- Prove2me | solution 1 for GlobalTheory.GaussSubst.gaussAbs_aeval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:04:58.68227+00:00
-- url     : https://prove2.me/submissions/22365248-77ea-4fa3-b73b-b63db0e650fd

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Theorems.hex_21.hex_66.Thm_GlobalTheory_GaussSubst_gaussAbs_nonneg
import Theorems.hex_4b.hex_bb.Thm_GlobalTheory_GaussSubst_gaussAbs_pow_le_one
import Theorems.hex_2e.hex_5a.Thm_GlobalTheory_GaussSubst_gaussAbs_prod_le_one
import Theorems.hex_26.hex_e7.Thm_GlobalTheory_GaussSubst_gaussAbs_C_mul_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_54.hex_be.Thm_ReciprocityTheory_MultiplicativeHeights_coeff_le_gauss_abs
import Theorems.hex_88.hex_f3.Thm_ReciprocityTheory_MultiplicativeHeights_finite_place_sum_le
import Theorems.hex_0e.hex_76.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_abs_le_of_coeff_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial
open GlobalTheory GlobalTheory.GaussSubst
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
namespace GlobalTheory.GaussSubst
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E) (σ τ : Type)
    (φ : σ → MvPolynomial τ E) (g : MvPolynomial σ E),
    (∀ i, ReciprocityTheory.MultiplicativeHeights.gaussAbs v (φ i) ≤ 1) →
      ReciprocityTheory.MultiplicativeHeights.gaussAbs v (aeval φ g) ≤ ReciprocityTheory.MultiplicativeHeights.gaussAbs v g := by
  intro E _ _ v σ τ φ g h
  have h0 := gaussAbs_nonneg v g
  refine ReciprocityTheory.MultiplicativeHeights.gauss_abs_le_of_coeff_le v _ h0 fun t => ?_
  rw [aeval_def, eval₂_eq, coeff_sum]
  refine ReciprocityTheory.MultiplicativeHeights.finite_place_sum_le v _ _ h0 fun s _ => ?_
  have hprod : ReciprocityTheory.MultiplicativeHeights.gaussAbs v (∏ i ∈ s.support, φ i ^ s i) ≤ 1 :=
    gaussAbs_prod_le_one v _ _ fun i _ => gaussAbs_pow_le_one v _ (h i) _
  have hC := gaussAbs_C_mul_le v (coeff s g) _ hprod
  rw [MvPolynomial.algebraMap_eq]
  exact (ReciprocityTheory.MultiplicativeHeights.coeff_le_gauss_abs v _ t).trans
    (hC.trans (ReciprocityTheory.MultiplicativeHeights.coeff_le_gauss_abs v g s))
end GlobalTheory.GaussSubst
