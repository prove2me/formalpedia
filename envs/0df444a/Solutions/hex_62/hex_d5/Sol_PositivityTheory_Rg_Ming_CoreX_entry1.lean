-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.entry1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:08.397648+00:00
-- url     : https://prove2.me/submissions/5e6a13bd-f241-47f8-b00d-b3da123ea033

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution {c ϖ : kˣ} (hϖ : valuation k (ϖ : k) < 1) (t : k) (y : 𝒪[k])
    (h : valuation k ((c : k) * y + t) ≤ valuation k (c : k) * valuation k (ϖ : k)) :
    valuation k t ≤ valuation k (c : k) := by
  have e : t = ((c : k) * y + t) - (c : k) * y := by ring
  rw [e]
  apply Valuation.map_sub_le
  · exact h.trans (mul_le_of_le_one_right' hϖ.le)
  · rw [Valuation.map_mul]; exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 y.2)
end PositivityTheory.Rg.Ming.CoreX
