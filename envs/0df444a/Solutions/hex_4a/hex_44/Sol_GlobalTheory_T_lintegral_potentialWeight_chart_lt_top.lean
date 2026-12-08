-- Prove2me | solution 1 for GlobalTheory.T.lintegral_potentialWeight_chart_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:26:00.95352+00:00
-- url     : https://prove2.me/submissions/eb3413bd-d007-4c54-bcad-91ca833ef469

import Mathlib
import Definitions.hex_ab.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPotentialWeightChartLtTop
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPotentialWeightChartLtTopStatement
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_ScalarPoin_lintegral_kaF_lt_top
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∃ s0 : ℝ, ∀ s : ℝ, s0 ≤ s → ∫⁻ z, ENNReal.ofReal (kaF X x0 s z) ∂muF X x0 < ⊤ := by
  first | exact @GlobalTheory.ScalarPoin.lintegral_kaF_lt_top | exact GlobalTheory.ScalarPoin.lintegral_kaF_lt_top | (intros; apply GlobalTheory.ScalarPoin.lintegral_kaF_lt_top <;> assumption)
end _root_.GlobalTheory.T
