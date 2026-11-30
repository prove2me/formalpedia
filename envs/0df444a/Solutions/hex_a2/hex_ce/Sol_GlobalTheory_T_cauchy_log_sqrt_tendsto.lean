-- Prove2me | solution 1 for GlobalTheory.T.cauchy_log_sqrt_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:40.635607+00:00
-- url     : https://prove2.me/submissions/33d446f8-2e6b-4e7d-86b9-8eb6a7d34532

import Mathlib
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendsto
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_6e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendstoStatement
import Theorems.hex_d0.hex_06.Thm_GlobalTheory_Mean4Cauchy_exists_tendsto_of_log_pow_div_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : ℝ → ℝ) (C R₀ : ℝ) (d : ℕ), (∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |F R - F R'| ≤ C * Real.log R ^ d / Real.sqrt R) → ∃ L, Tendsto F atTop (𝓝 L) := by
  first | exact @GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt | exact GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt | (intros; apply GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt <;> assumption)
end _root_.GlobalTheory.T
