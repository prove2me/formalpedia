-- Prove2me | solution 1 for LiCriterion.biconditional_rh_li_of_weighted_standard_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:57:14.836928+00:00
-- url     : https://prove2.me/submissions/1fc7f662-6131-4ea3-91a1-7fb9eb88f406

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Theorems.hex_8c.hex_9f.Thm_LiCriterion_rh_equiv_mathlib
import Theorems.hex_86.hex_d5.Thm_LiCriterion_li_criterion_equiv_of_weighted_standard_hypotheses


set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by
  rw [rh_equiv_mathlib]
  exact li_criterion_equiv_of_weighted_standard_hypotheses hgenus hhad
end LiCriterion
