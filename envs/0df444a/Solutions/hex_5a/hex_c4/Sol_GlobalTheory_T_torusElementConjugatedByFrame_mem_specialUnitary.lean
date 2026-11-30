-- Prove2me | solution 1 for GlobalTheory.T.torusElementConjugatedByFrame_mem_specialUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:06.848294+00:00
-- url     : https://prove2.me/submissions/2c79fc32-621c-4ca5-b03e-010fd6bb0160

import Mathlib
import Definitions.hex_ea.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementConjugatedByFrameMemSpecialUnitary
import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_8a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementConjugatedByFrameMemSpecialUnitaryStatement
import Theorems.hex_07.hex_3f.Thm_GlobalTheory_TorusFrame_torusGL_mem_realSU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r) (hx : IsOrth X x) (θ : X.Ψ → Fin (r - 1) → ℝ), torusGL hx θ ∈ realSU X.Ψ X.Gm := by
  first | exact @GlobalTheory.TorusFrame.torusGL_mem_realSU | exact GlobalTheory.TorusFrame.torusGL_mem_realSU | (intros; apply GlobalTheory.TorusFrame.torusGL_mem_realSU <;> assumption)
end _root_.GlobalTheory.T
