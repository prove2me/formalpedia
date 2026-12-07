-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.AbsSt.DF.ept_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:20:00.752414+00:00
-- url     : https://prove2.me/submissions/8267e5ee-7dab-4d93-b2e4-1560c72eb641

import Mathlib
import Definitions.hex_45.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtEvalCurve
import Definitions.hex_58.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramXApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
theorem solution (v : Fin m → Fin n → ℂ) (a : Fin m) (j : Fin n) : ept v (a, j, true) = star (v a j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
