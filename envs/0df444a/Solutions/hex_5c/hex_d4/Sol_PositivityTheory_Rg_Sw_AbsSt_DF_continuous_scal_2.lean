-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.AbsSt.DF.continuous_scal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:58.242085+00:00
-- url     : https://prove2.me/submissions/da252608-3859-43ce-8bee-fb010048bbfa

import Mathlib
import Definitions.hex_5a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtPhi
import Definitions.hex_6b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousGramX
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
theorem solution (α : Fin n → ℝ) : Continuous (scal (m := m) α) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
