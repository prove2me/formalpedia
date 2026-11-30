-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion.u72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:43:16.940379+00:00
-- url     : https://prove2.me/submissions/22b86a96-8193-45e3-878d-b77e58a7ac6e

import Definitions.hex_86.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeActionExpansion
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Theorems.hex_6c.hex_4b.Thm_Formalism_FourierDecayAlt_P_PolynomialDegreeExpansion_first_polynomial_degree
import Theorems.hex_d5.hex_0d.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_first_polynomial_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.RealWeightedForms
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
theorem _root_.solution : CombinedDegreeSizeBound := by
  intro A S V _ _ _ _ _ _ _ _ _ _ ρ QQ q f fi s w n vA vB vAv vBv K sl x α β grid hData hG0 hImp
    hinj hadm
  have hdeg := first_polynomial_degree A S V ρ QQ q f fi s w n vA vB vAv vBv K sl x grid hData hinj
  calc ‖s‖ ^ K * ‖frm ρ (RRw QQ w) (act (Vw f s w) x) x‖
      = ‖s ^ K * frm ρ (RRw QQ w) (act (Vw f s w) x) x‖ := by rw [norm_mul, norm_pow]
    _ = ‖∑ j : Fin K → Fin (2 * n + 1), ((∏ a, F7.lagCo (grid a) (j a) : ℝ) : ℂ) *
          WK ρ QQ f s w vA vB vAv vBv sl (fun a => grid a (j a)) x‖ := by rw [hdeg]
    _ ≤ ∑ j : Fin K → Fin (2 * n + 1), ‖((∏ a, F7.lagCo (grid a) (j a) : ℝ) : ℂ) *
          WK ρ QQ f s w vA vB vAv vBv sl (fun a => grid a (j a)) x‖ := norm_sum_le _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => abs_nonneg _)
      have h := Real.abs_le_sqrt (first_polynomial_size A S V ρ QQ q f fi s w n vA vB vAv vBv K sl x α β
        (fun a => grid a (j a)) hData hG0 hImp (hadm j).1 (hadm j).2)
      rwa [abs_norm] at h
end Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
