-- Prove2me | solution 1 for GlobalTheory.T.bigCellChartDifferential_skew_and_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:33.14549+00:00
-- url     : https://prove2.me/submissions/704f81ee-8ee8-47ff-a395-d8851d5e3252

import Mathlib
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobeniusStatement
import Theorems.hex_99.hex_18.Thm_GlobalTheory_CellDens_DNorm_dchart_skew_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (v : EE k r), ((dchart k r v)ᴴ * Hpk k r + Hpk k r * dchart k r v = 0) ∧ (∑ i, ∑ j, ‖dchart k r v i j‖ ^ 2) = ‖v.1.1‖ ^ 2 + ‖v.1.2‖ ^ 2 + 2 * (∑ a, ‖v.2.1 a‖ ^ 2) + ‖v.2.2‖ ^ 2 := by
  first | exact @GlobalTheory.CellDens.DNorm.dchart_skew_norm | exact GlobalTheory.CellDens.DNorm.dchart_skew_norm | (intros; apply GlobalTheory.CellDens.DNorm.dchart_skew_norm <;> assumption)
end _root_.GlobalTheory.T
