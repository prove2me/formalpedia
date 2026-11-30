-- Prove2me | solution 1 for LiCriterion.li_criterion_equiv_of_weighted_standard_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:33:23.146361+00:00
-- url     : https://prove2.me/submissions/cbdd3c39-5811-4549-8836-1930eb4aa5b2

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_c2.hex_d1.Thm_LiCriterion_weighted_paired_sum_formula_of_standard_hypotheses
import Theorems.hex_30.hex_35.Thm_LiCriterion_li_equiv_from_weighted_sum_formula

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ((∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by
  have hsum : ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
            (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ :=
    weighted_paired_sum_formula_of_standard_hypotheses hgenus hhad
  exact li_equiv_from_weighted_sum_formula hgenus hsum
end LiCriterion
