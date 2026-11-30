-- Prove2me | solution 1 for GlobalTheory.T.high_degree_in_power_sum_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:12:14.997497+00:00
-- url     : https://prove2.me/submissions/2c25940f-405c-47e0-9438-4c0e1ffaee93

import Mathlib
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdeal
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Theorems.hex_18.hex_f1.Thm_GlobalTheory_coinvariant_vanish_above_top_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N d : ℕ) (P : MvPolynomial (Fin N) ℝ), P.IsHomogeneous d → N * (N - 1) / 2 < d → P ∈ Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) := by
  first | exact @GlobalTheory.coinvariant_vanish_above_top_degree | exact GlobalTheory.coinvariant_vanish_above_top_degree | (intros; apply GlobalTheory.coinvariant_vanish_above_top_degree <;> assumption)
end _root_.GlobalTheory.T
