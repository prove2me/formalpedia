-- Prove2me | solution 1 for LiCriterion.li_criterion_from_sum_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:36:51.775042+00:00
-- url     : https://prove2.me/submissions/798f7c00-3755-465f-b361-6a05dd413866

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_20.hex_aa.Thm_LiCriterion_li_equiv_from_sum_formula

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (Hsum : ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ) :
    (∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1/2) ↔
    (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) := by
  exact li_equiv_from_sum_formula hgenus Hsum
end LiCriterion
