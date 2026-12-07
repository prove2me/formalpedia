-- Prove2me | solution 2 for GlobalTheory.T.exists_haarIntegral_eq_unitriangularChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:53.696319+00:00
-- url     : https://prove2.me/submissions/06b4b513-9f97-4a50-a32e-d439184b0441

import Mathlib
import Definitions.hex_a7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarIntegralEqUnitriangularChart
import Mathlib
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_b6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarIntegralEqUnitriangularChartStatement
import Theorems.hex_37.hex_4e.Thm_GlobalTheory_FlagQuotHaar_exists_haarChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume GlobalTheory.FlagQuotHaar
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ HaarChart X c := by
  first | exact @GlobalTheory.FlagQuotHaar.exists_haarChart | exact GlobalTheory.FlagQuotHaar.exists_haarChart | (intros; apply GlobalTheory.FlagQuotHaar.exists_haarChart <;> assumption)
end _root_.GlobalTheory.T
