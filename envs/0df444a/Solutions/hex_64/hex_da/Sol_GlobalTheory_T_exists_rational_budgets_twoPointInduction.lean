-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_budgets_twoPointInduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:06.371483+00:00
-- url     : https://prove2.me/submissions/6f7b31aa-82c3-491f-aa9f-31b00ee980a8

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalBudgetsTwoPointInduction
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_9e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalBudgetsTwoPointInductionStatement
import Theorems.hex_e8.hex_6f.Thm_GlobalTheory_PairStep_exists_rat_budgets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n r : ℕ) (c : ℕ → ℝ), 0 < r → (∀ e ∈ Finset.Icc 1 n, 0 < c e) → ∑ e ∈ Finset.Icc 1 n, (2 : ℝ) ^ (1 / (e : ℝ)) * e / c e ≤ 1 → ∃ (h : ℕ → ℚ), (∀ e, 0 < h e) ∧ ∑ e ∈ Finset.Icc 1 n, h e < 1 / (r : ℚ) ∧ ∀ e ∈ Finset.Icc 1 n, ∀ t : ℤ, c e ^ e < (t : ℝ) / (r : ℝ) ^ e → 2 * (e : ℚ) ^ e < h e ^ e * t := by
  first | exact @GlobalTheory.PairStep.exists_rat_budgets | exact GlobalTheory.PairStep.exists_rat_budgets | (intros; apply GlobalTheory.PairStep.exists_rat_budgets <;> assumption)
end _root_.GlobalTheory.T
