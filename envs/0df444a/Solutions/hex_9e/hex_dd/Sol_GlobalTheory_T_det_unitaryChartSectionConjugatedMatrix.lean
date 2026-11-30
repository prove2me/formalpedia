-- Prove2me | solution 1 for GlobalTheory.T.det_unitaryChartSectionConjugatedMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:19.622866+00:00
-- url     : https://prove2.me/submissions/8506154d-55c1-4185-9e6f-f67fe542f002

import Mathlib
import Definitions.hex_29.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetUnitaryChartSectionConjugatedMatrix
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_70.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetUnitaryChartSectionConjugatedMatrixStatement
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_SUChartSection_det_secM_eq_one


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
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ {w : V (nd X)}, cpt X x w ∈ X.dom → ∀ τ : X.Ψ, (secM X x w τ).det = 1 := by
  first | exact @GlobalTheory.SUChartSection.det_secM_eq_one | exact GlobalTheory.SUChartSection.det_secM_eq_one | (intros; apply GlobalTheory.SUChartSection.det_secM_eq_one <;> assumption)
end _root_.GlobalTheory.T
