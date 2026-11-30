-- Prove2me | solution 1 for spectralRadius_aeval_sub_smul_one_le_polynomialSupNorm_sub_C_closure_numericalRange_of_forall_symmetrized_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:00:23.997398+00:00
-- url     : https://prove2.me/submissions/81b7c717-ce02-4f1b-a47f-5cd4cf44a760

import Definitions.hex_22.hex_98.Def_Operator_Crouzeix_ConvexRunge
import Definitions.hex_a2.hex_b9.Def_Operator_Crouzeix_NormalProduct
import Definitions.hex_7c.hex_59.Def_Operator_Crouzeix_SmoothSupportDomain
import Definitions.hex_5b.hex_3d.Def_Operator_NumericalRange_Convex
import Definitions.hex_ad.hex_bc.Def_Operator_NumericalRange_Nonempty
import Definitions.hex_2d.hex_68.Def_Operator_Crouzeix_NormalProductSymmetrized
import Theorems.hex_da.hex_cd.Thm_spectrum_aeval_subset_closedBall_shift_closure_numericalRange_of_forall_symmetrized_bound
import Theorems.hex_a4.hex_12.Thm_polynomialSupNorm_nonneg


set_option autoImplicit false
open Complex Polynomial Set
open scoped InnerProductSpace Pointwise
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (c : ℂ) {R : ℝ}
    (hA : ‖A - c • (1 : E →L[ℂ] E)‖ < R)
    (hsymm : ∀ q : Polynomial ℂ,
      ‖Polynomial.aeval A q +
          star (crouzeixPolynomialAuxiliaryOperator A
            (SmoothJordanDomain.ball c R
              ((norm_nonneg (A - c • 1)).trans_lt hA)) q)‖ ≤
        2 * polynomialSupNorm q (closure (numericalRange A)))
    (p : Polynomial ℂ) (b : ℂ) :
    spectralRadius ℂ
        (Polynomial.aeval A p - b • (1 : E →L[ℂ] E)) ≤
      ((polynomialSupNorm (p - Polynomial.C b)
        (closure (numericalRange A))).toNNReal : ENNReal) := by
  have hm : 0 ≤ polynomialSupNorm (p - Polynomial.C b)
      (closure (numericalRange A)) := polynomialSupNorm_nonneg _ _
  have hshift : spectrum ℂ
      (Polynomial.aeval A p - b • (1 : E →L[ℂ] E)) =
      spectrum ℂ (Polynomial.aeval A p) - ({b} : Set ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq]
  refine iSup₂_le fun w hw => ?_
  rw [hshift] at hw
  obtain ⟨z, hz, b', hb', rfl⟩ := hw
  rw [Set.mem_singleton_iff] at hb'
  subst b'
  have hzball :=
    spectrum_aeval_subset_closedBall_shift_closure_numericalRange_of_forall_symmetrized_bound
      A c hA hsymm p b hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hzball
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
    Real.coe_toNNReal _ hm]
  exact hzball
