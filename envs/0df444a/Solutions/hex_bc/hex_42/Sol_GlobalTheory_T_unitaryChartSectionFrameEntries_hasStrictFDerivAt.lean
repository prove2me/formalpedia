-- Prove2me | solution 1 for GlobalTheory.T.unitaryChartSectionFrameEntries_hasStrictFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:25:05.466501+00:00
-- url     : https://prove2.me/submissions/b4d10d84-4fbf-4926-9416-ed846d9d29c0

import Mathlib
import Definitions.hex_54.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAt
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_fb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement
import Theorems.hex_ff.hex_56.Thm_GlobalTheory_SUChartSection_yF_hasStrictFDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → HasStrictFDerivAt (yF X) (dY X) 0 := by
  first | exact @GlobalTheory.SUChartSection.yF_hasStrictFDerivAt | exact GlobalTheory.SUChartSection.yF_hasStrictFDerivAt | (intros; apply GlobalTheory.SUChartSection.yF_hasStrictFDerivAt <;> assumption)
end _root_.GlobalTheory.T
