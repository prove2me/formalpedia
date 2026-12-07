-- Prove2me | solution 2 for GlobalTheory.SUChartSection.yF_apply_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:45.722395+00:00
-- url     : https://prove2.me/submissions/8da63be6-5419-4035-9024-d730bdeeec82

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_fb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactorStatement
import Definitions.hex_2d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonal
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
open GlobalTheory GlobalTheory.SUChartSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) (w : V (nd X)) (τ : X.Ψ) (a b : Fin r) :
    yF X w τ a b = ∑ k, nmat X w τ a k * gsB X w τ k b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
